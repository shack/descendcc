module

/-!
# Generic small-step semantics, simulations and behaviours

A language-independent framework for compiler correctness proofs, modelled on
CompCert's `common/Smallstep.v` and `common/Behaviors.v`.

* A `Semantics` is a transition system whose steps are labelled with finite
  traces of observable events (the empty trace marks a silent step), with
  initial and final states.
* The observable `Behavior`s of a program are termination, silent divergence,
  infinite reaction and going wrong (undefined behaviour).
* `FSim` / `BSim` are forward and backward simulations, with stuttering
  controlled by a well-founded order on an index type.
* Backward simulations imply that every behaviour of the target is an
  improvement of a behaviour of the source.
* Forward simulations can be turned into backward simulations if the source is
  receptive and the target is determinate.
* Simulations compose, so that a compiler can be verified pass by pass.
* A `Compiler` between two `Language`s is `Correct` if it yields backward
  simulations; correct compilers compose and preserve behaviours
  (`Compiler.Correct.preservation`, `Compiler.Correct.refinement`).

Everything is parametric in the type `Event` of observable events and the type
`Result` of final results; source and target languages only have to agree on
these.

The file only depends on Lean's core library.  It is a copy of
`Mean/Correct.lean` from the `mean` project.
-/

@[expose] public section

namespace Smallstep

/-! ## Preliminaries

Small library notions not available in Lean's core library. -/

/-- The reflexive-transitive closure of a relation. -/
inductive ReflTransGen {α : Sort _} (r : α → α → Prop) (a : α) : α → Prop where
  | refl : ReflTransGen r a a
  | tail {b c : α} : ReflTransGen r a b → r b c → ReflTransGen r a c

theorem ReflTransGen.transGen_tail {α : Sort _} {r : α → α → Prop} {a b c : α}
    (hab : ReflTransGen r a b) (hbc : r b c) : Relation.TransGen r a c := by
  induction hab generalizing c with
  | refl => exact .single hbc
  | tail _ hb ih => exact .tail (ih hb) hbc

/-- Two lists have the same length and corresponding elements are related. -/
inductive Forall₂ {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : Forall₂ R [] []
  | cons {a b l₁ l₂} : R a b → Forall₂ R l₁ l₂ → Forall₂ R (a :: l₁) (b :: l₂)

/-! ## Traces -/

/-- Finite traces of events. -/
abbrev Trace (Event : Type) := List Event

/-- Infinite traces of events. -/
abbrev TraceInf (Event : Type) := Nat → Event

namespace TraceInf

variable {Event : Type}

/-- Prepend an event to an infinite trace. -/
def cons (e : Event) (T : TraceInf Event) : TraceInf Event
  | 0 => e
  | n + 1 => T n

/-- Prepend a finite trace to an infinite trace. -/
def append : Trace Event → TraceInf Event → TraceInf Event
  | [], T => T
  | e :: t, T => cons e (append t T)

@[inherit_doc] scoped infixr:65 " ++ω " => append

@[simp] theorem nil_append (T : TraceInf Event) : [] ++ω T = T := rfl

@[simp] theorem cons_append (e : Event) (t : Trace Event) (T : TraceInf Event) :
    (e :: t) ++ω T = cons e (t ++ω T) := rfl

@[simp] theorem append_append (t₁ t₂ : Trace Event) (T : TraceInf Event) :
    (t₁ ++ t₂) ++ω T = t₁ ++ω (t₂ ++ω T) := by
  induction t₁ with
  | nil => rfl
  | cons e t₁ ih => simp [ih]

/-- The infinite trace produced by repeatedly applying `next` to a state `b`
and emitting `out` of each state. -/
def corec {β : Type} (out : β → Event) (next : β → β) (b : β) : TraceInf Event :=
  fun n => out (go n b)
where
  go : Nat → β → β
    | 0, b => b
    | n + 1, b => go n (next b)

theorem corec_eq {β : Type} (out : β → Event) (next : β → β) (b : β) :
    corec out next b = cons (out b) (corec out next (next b)) := by
  funext n
  cases n <;> rfl

end TraceInf

open TraceInf (append)
open scoped TraceInf

/-! ## Semantics -/

/-- A small-step semantics: a transition system whose transitions are labelled
with finite traces, together with initial and final states.  `final s r` means
that `s` is a final state with result `r`. -/
structure Semantics (Event : Type) (Result : Type) where
  State : Type
  step : State → Trace Event → State → Prop
  initial : State → Prop
  final : State → Result → Prop

namespace Semantics

variable {Event Result : Type} (L : Semantics Event Result)

/-- Zero or more transitions; the traces are concatenated. -/
inductive Star : L.State → Trace Event → L.State → Prop where
  | refl (s : L.State) : Star s [] s
  | step {s₁ s₂ s₃ : L.State} {t₁ t₂ t : Trace Event} :
      L.step s₁ t₁ s₂ → Star s₂ t₂ s₃ → t = t₁ ++ t₂ → Star s₁ t s₃

/-- One or more transitions; the traces are concatenated. -/
inductive Plus : L.State → Trace Event → L.State → Prop where
  | step {s₁ s₂ s₃ : L.State} {t₁ t₂ t : Trace Event} :
      L.step s₁ t₁ s₂ → L.Star s₂ t₂ s₃ → t = t₁ ++ t₂ → Plus s₁ t s₃

/-- `s` cannot make a transition. -/
def Nostep (s : L.State) : Prop :=
  ∀ t s', ¬ L.step s t s'

/-- `s` can perform infinitely many silent transitions.  This is a coinductive
notion, defined as membership in some predicate that is closed under taking
silent transitions (the greatest fixed point). -/
def ForeverSilent (s : L.State) : Prop :=
  ∃ P : L.State → Prop, P s ∧ ∀ x, P x → ∃ x', L.step x [] x' ∧ P x'

/-- `s` can perform infinitely many transitions emitting the infinite trace `T`,
infinitely many of which are not silent.  Coinductive, like `ForeverSilent`. -/
def ForeverReactive (s : L.State) (T : TraceInf Event) : Prop :=
  ∃ P : L.State → TraceInf Event → Prop, P s T ∧
    ∀ x T, P x T → ∃ t x' T', L.Star x t x' ∧ t ≠ [] ∧ T = t ++ω T' ∧ P x' T'

/-- Each transition emits at most one event. -/
def SingleEvents : Prop :=
  ∀ ⦃s t s'⦄, L.step s t s' → t.length ≤ 1

/-- `s` is safe: every state reachable from `s` by silent transitions is final or
can make a transition.  (States reachable only after emitting events are not
constrained: the program may still go wrong later, with a trace that tells
where.) -/
def Safe (s : L.State) : Prop :=
  ∀ s', L.Star s [] s' → (∃ r, L.final s' r) ∨ ∃ t s'', L.step s' t s''

/-- Traces matching w.r.t. a relation on events: they have the same length and
corresponding events match.  Typically, `ME e₁ e₂` holds if `e₁` and `e₂` are
the same event up to the inputs provided by the environment. -/
abbrev MatchTraces (ME : Event → Event → Prop) : Trace Event → Trace Event → Prop :=
  Forall₂ ME

/-- `L` is receptive w.r.t. a matching relation on events: if a state can
perform a transition, it can perform a transition with every matching trace. -/
structure Receptive (ME : Event → Event → Prop) : Prop where
  receptive : ∀ ⦃s t₁ s₁ t₂⦄, L.step s t₁ s₁ → MatchTraces ME t₁ t₂ → ∃ s₂, L.step s t₂ s₂
  singleEvents : L.SingleEvents

/-- `L` is determinate w.r.t. a matching relation on events: transitions from the
same state have matching traces, and lead to the same state if the traces are
equal.  Initial states and final results are unique, and final states cannot
make transitions. -/
structure Determinate (ME : Event → Event → Prop) : Prop where
  determ : ∀ ⦃s t₁ s₁ t₂ s₂⦄, L.step s t₁ s₁ → L.step s t₂ s₂ →
    MatchTraces ME t₁ t₂ ∧ (t₁ = t₂ → s₁ = s₂)
  singleEvents : L.SingleEvents
  initialDeterm : ∀ ⦃s₁ s₂⦄, L.initial s₁ → L.initial s₂ → s₁ = s₂
  finalNostep : ∀ ⦃s r⦄, L.final s r → L.Nostep s
  finalDeterm : ∀ ⦃s r₁ r₂⦄, L.final s r₁ → L.final s r₂ → r₁ = r₂

end Semantics

/-! ## Basic properties of `Star` and `Plus` -/

namespace Semantics

variable {Event Result : Type} {L : Semantics Event Result}

namespace Star

theorem one {s s' : L.State} {t : Trace Event} (h : L.step s t s') : L.Star s t s' :=
  .step h (.refl s') (List.append_nil t).symm

theorem trans {s₁ s₂ s₃ : L.State} {t₁ t₂ : Trace Event}
    (h₁ : L.Star s₁ t₁ s₂) (h₂ : L.Star s₂ t₂ s₃) : L.Star s₁ (t₁ ++ t₂) s₃ := by
  induction h₁ with
  | refl => exact h₂
  | step hs _ ht ih => exact .step hs (ih h₂) (by simp [ht])

theorem trans' {s₁ s₂ s₃ : L.State} {t₁ t₂ t : Trace Event}
    (h₁ : L.Star s₁ t₁ s₂) (h₂ : L.Star s₂ t₂ s₃) (ht : t = t₁ ++ t₂) : L.Star s₁ t s₃ :=
  ht ▸ h₁.trans h₂

theorem right {s₁ s₂ s₃ : L.State} {t₁ t₂ : Trace Event}
    (h₁ : L.Star s₁ t₁ s₂) (h₂ : L.step s₂ t₂ s₃) : L.Star s₁ (t₁ ++ t₂) s₃ :=
  h₁.trans (one h₂)

/-- A sequence of transitions is empty or nonempty. -/
theorem inv {s s' : L.State} {t : Trace Event} (h : L.Star s t s') :
    (s = s' ∧ t = []) ∨ L.Plus s t s' := by
  cases h with
  | refl => exact .inl ⟨rfl, rfl⟩
  | step hs hst ht => exact .inr (.step hs hst ht)

/-- In a sequence of transitions with empty trace, all transitions are silent. -/
theorem nil_step {s s' : L.State} (h : L.Star s [] s') :
    s = s' ∨ ∃ s'', L.step s [] s'' ∧ L.Star s'' [] s' := by
  cases h with
  | refl => exact .inl rfl
  | step hs hst ht =>
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp ht.symm
    exact .inr ⟨_, hs, hst⟩

end Star

namespace Plus

theorem one {s s' : L.State} {t : Trace Event} (h : L.step s t s') : L.Plus s t s' :=
  .step h (.refl s') (List.append_nil t).symm

theorem star {s s' : L.State} {t : Trace Event} (h : L.Plus s t s') : L.Star s t s' := by
  cases h with
  | step hs hst ht => exact .step hs hst ht

theorem left {s₁ s₂ s₃ : L.State} {t₁ t₂ : Trace Event}
    (h₁ : L.step s₁ t₁ s₂) (h₂ : L.Star s₂ t₂ s₃) : L.Plus s₁ (t₁ ++ t₂) s₃ :=
  .step h₁ h₂ rfl

theorem trans_star {s₁ s₂ s₃ : L.State} {t₁ t₂ : Trace Event}
    (h₁ : L.Plus s₁ t₁ s₂) (h₂ : L.Star s₂ t₂ s₃) : L.Plus s₁ (t₁ ++ t₂) s₃ := by
  cases h₁ with
  | step hs hst ht => exact .step hs (hst.trans h₂) (by simp [ht])

theorem _root_.Smallstep.Semantics.Star.trans_plus {s₁ s₂ s₃ : L.State} {t₁ t₂ : Trace Event}
    (h₁ : L.Star s₁ t₁ s₂) (h₂ : L.Plus s₂ t₂ s₃) : L.Plus s₁ (t₁ ++ t₂) s₃ := by
  cases h₁.inv with
  | inl h => obtain ⟨rfl, rfl⟩ := h; exact h₂
  | inr h => exact h.trans_star h₂.star

theorem trans {s₁ s₂ s₃ : L.State} {t₁ t₂ : Trace Event}
    (h₁ : L.Plus s₁ t₁ s₂) (h₂ : L.Plus s₂ t₂ s₃) : L.Plus s₁ (t₁ ++ t₂) s₃ :=
  h₁.trans_star h₂.star

end Plus

/-! ## Basic properties of safety and infinite executions -/

namespace Safe

/-- Safety is preserved by silent transitions. -/
theorem star {s s' : L.State} (h : L.Safe s) (hst : L.Star s [] s') : L.Safe s' :=
  fun _ h' => h _ (hst.trans h')

end Safe

namespace ForeverSilent

theorem unfold {s : L.State} (h : L.ForeverSilent s) :
    ∃ s', L.step s [] s' ∧ L.ForeverSilent s' := by
  obtain ⟨P, hs, hP⟩ := h
  obtain ⟨s', hst, hs'⟩ := hP s hs
  exact ⟨s', hst, P, hs', hP⟩

theorem fold {s s' : L.State} (hst : L.step s [] s') (h : L.ForeverSilent s') :
    L.ForeverSilent s := by
  obtain ⟨P, hs', hP⟩ := h
  refine ⟨fun x => x = s ∨ P x, .inl rfl, ?_⟩
  rintro x (rfl | hx)
  · exact ⟨s', hst, .inr hs'⟩
  · obtain ⟨x', hx', hP'⟩ := hP x hx
    exact ⟨x', hx', .inr hP'⟩

end ForeverSilent

namespace ForeverReactive

theorem unfold {s : L.State} {T : TraceInf Event} (h : L.ForeverReactive s T) :
    ∃ t s' T', L.Star s t s' ∧ t ≠ [] ∧ T = t ++ω T' ∧ L.ForeverReactive s' T' := by
  obtain ⟨P, hs, hP⟩ := h
  obtain ⟨t, s', T', hst, ht, hT, hs'⟩ := hP s T hs
  exact ⟨t, s', T', hst, ht, hT, P, hs', hP⟩

end ForeverReactive

end Semantics

/-! ## Behaviours -/

/-- The observable behaviour of a program execution. -/
inductive Behavior (Event Result : Type) where
  /-- Termination with a finite trace and a result. -/
  | terminates (t : Trace Event) (r : Result)
  /-- A finite trace followed by infinitely many silent transitions. -/
  | diverges (t : Trace Event)
  /-- Infinitely many transitions with an infinite trace. -/
  | reacts (T : TraceInf Event)
  /-- A finite trace followed by a stuck, non-final state. -/
  | goesWrong (t : Trace Event)

namespace Behavior

variable {Event Result : Type}

/-- The behaviour does not go wrong. -/
def NotWrong : Behavior Event Result → Prop
  | goesWrong _ => False
  | _ => True

/-- Prepend a finite trace to a behaviour. -/
def app (t : Trace Event) : Behavior Event Result → Behavior Event Result
  | terminates t' r => terminates (t ++ t') r
  | diverges t' => diverges (t ++ t')
  | reacts T => reacts (t ++ω T)
  | goesWrong t' => goesWrong (t ++ t')

/-- `t` is a prefix of the trace of `b`. -/
def Prefix (t : Trace Event) (b : Behavior Event Result) : Prop :=
  ∃ b', b = app t b'

/-- `b₂` improves on `b₁`: they are equal, or `b₁` goes wrong after a trace `t`
and `b₂` starts with `t` (but may continue arbitrarily). -/
def Improves (b₁ b₂ : Behavior Event Result) : Prop :=
  b₁ = b₂ ∨ ∃ t, b₁ = goesWrong t ∧ Prefix t b₂

theorem Improves.refl (b : Behavior Event Result) : Improves b b :=
  .inl rfl

/-- Going wrong immediately is improved by every behaviour. -/
theorem Improves.goesWrong_nil (b : Behavior Event Result) : Improves (goesWrong []) b := by
  refine .inr ⟨[], rfl, b, ?_⟩
  cases b <;> simp [app]

end Behavior

namespace Semantics

variable {Event Result : Type} (L : Semantics Event Result)

/-- The behaviours of executions starting in a state. -/
inductive StateBehaves (s : L.State) : Behavior Event Result → Prop where
  | terminates {t s' r} : L.Star s t s' → L.final s' r → StateBehaves s (.terminates t r)
  | diverges {t s'} : L.Star s t s' → L.ForeverSilent s' → StateBehaves s (.diverges t)
  | reacts {T} : L.ForeverReactive s T → StateBehaves s (.reacts T)
  | goesWrong {t s'} : L.Star s t s' → L.Nostep s' → (∀ r, ¬ L.final s' r) →
      StateBehaves s (.goesWrong t)

/-- The behaviours of a program: the behaviours of its initial states, or going
wrong immediately if there is no initial state. -/
inductive ProgramBehaves : Behavior Event Result → Prop where
  | runs {s b} : L.initial s → L.StateBehaves s b → ProgramBehaves b
  | initiallyWrong : (∀ s, ¬ L.initial s) → ProgramBehaves (.goesWrong [])

end Semantics

/-! ## Forward simulations -/

variable {Event Result : Type}

/-- A forward simulation from `L₁` to `L₂`: every transition of `L₁` is matched
by one or more transitions of `L₂` with the same trace, or by zero or more
transitions if the index decreases w.r.t. a well-founded order (stuttering). -/
structure FSim (L₁ L₂ : Semantics Event Result) where
  Index : Type
  order : Index → Index → Prop
  wf : WellFounded order
  Match : Index → L₁.State → L₂.State → Prop
  initial : ∀ s₁, L₁.initial s₁ → ∃ i s₂, L₂.initial s₂ ∧ Match i s₁ s₂
  final : ∀ i s₁ s₂ r, Match i s₁ s₂ → L₁.final s₁ r → L₂.final s₂ r
  simulation : ∀ s₁ t s₁', L₁.step s₁ t s₁' → ∀ i s₂, Match i s₁ s₂ →
    ∃ i' s₂', (L₂.Plus s₂ t s₂' ∨ (L₂.Star s₂ t s₂' ∧ order i' i)) ∧ Match i' s₁' s₂'

/-- There is a forward simulation from `L₁` to `L₂`. -/
def ForwardSimulation (L₁ L₂ : Semantics Event Result) : Prop :=
  Nonempty (FSim L₁ L₂)

/-! ## Backward simulations -/

/-- A backward simulation from `L₁` to `L₂`: every transition of `L₂` is matched
by one or more transitions of `L₁` with the same trace, or by zero or more
transitions if the index decreases w.r.t. a well-founded order.  Only safe
states of `L₁` have to be matched: once `L₁` goes wrong, `L₂` may do anything. -/
structure BSim (L₁ L₂ : Semantics Event Result) where
  Index : Type
  order : Index → Index → Prop
  wf : WellFounded order
  Match : Index → L₁.State → L₂.State → Prop
  initialExists : ∀ s₁, L₁.initial s₁ → ∃ s₂, L₂.initial s₂
  initial : ∀ s₁ s₂, L₁.initial s₁ → L₂.initial s₂ → ∃ i s₁', L₁.initial s₁' ∧ Match i s₁' s₂
  final : ∀ i s₁ s₂ r, Match i s₁ s₂ → L₁.Safe s₁ → L₂.final s₂ r →
    ∃ s₁', L₁.Star s₁ [] s₁' ∧ L₁.final s₁' r
  progress : ∀ i s₁ s₂, Match i s₁ s₂ → L₁.Safe s₁ →
    (∃ r, L₂.final s₂ r) ∨ ∃ t s₂', L₂.step s₂ t s₂'
  simulation : ∀ s₂ t s₂', L₂.step s₂ t s₂' → ∀ i s₁, Match i s₁ s₂ → L₁.Safe s₁ →
    ∃ i' s₁', (L₁.Plus s₁ t s₁' ∨ (L₁.Star s₁ t s₁' ∧ order i' i)) ∧ Match i' s₁' s₂'

/-- There is a backward simulation from `L₁` to `L₂`. -/
def BackwardSimulation (L₁ L₂ : Semantics Event Result) : Prop :=
  Nonempty (BSim L₁ L₂)

namespace FSim

variable {L₁ L₂ L₃ : Semantics Event Result}

/-! ### Simpler forms of forward simulations -/

/-- A forward simulation whose stuttering steps are controlled by a well-founded
order on the states of `L₁`. -/
def ofStarWf (Match : L₁.State → L₂.State → Prop) (order : L₁.State → L₁.State → Prop)
    (wf : WellFounded order)
    (initial : ∀ s₁, L₁.initial s₁ → ∃ s₂, L₂.initial s₂ ∧ Match s₁ s₂)
    (final : ∀ s₁ s₂ r, Match s₁ s₂ → L₁.final s₁ r → L₂.final s₂ r)
    (simulation : ∀ s₁ t s₁', L₁.step s₁ t s₁' → ∀ s₂, Match s₁ s₂ →
      ∃ s₂', (L₂.Plus s₂ t s₂' ∨ (L₂.Star s₂ t s₂' ∧ order s₁' s₁)) ∧ Match s₁' s₂') :
    FSim L₁ L₂ where
  Index := L₁.State
  order := order
  wf := wf
  Match i s₁ s₂ := i = s₁ ∧ Match s₁ s₂
  initial s₁ h := by
    obtain ⟨s₂, h₂, hm⟩ := initial s₁ h
    exact ⟨s₁, s₂, h₂, rfl, hm⟩
  final _ s₁ s₂ r hm h := final s₁ s₂ r hm.2 h
  simulation s₁ t s₁' h i s₂ hm := by
    obtain ⟨hi, hm⟩ := hm
    obtain ⟨s₂', hst, hm'⟩ := simulation s₁ t s₁' h s₂ hm
    exact ⟨s₁', s₂', hi ▸ hst, rfl, hm'⟩

/-- A forward simulation in which every transition of `L₁` is matched by one or
more transitions of `L₂`, or by none if the measure decreases (a silent
stuttering step). -/
def ofStar (Match : L₁.State → L₂.State → Prop) (measure : L₁.State → Nat)
    (initial : ∀ s₁, L₁.initial s₁ → ∃ s₂, L₂.initial s₂ ∧ Match s₁ s₂)
    (final : ∀ s₁ s₂ r, Match s₁ s₂ → L₁.final s₁ r → L₂.final s₂ r)
    (simulation : ∀ s₁ t s₁', L₁.step s₁ t s₁' → ∀ s₂, Match s₁ s₂ →
      (∃ s₂', L₂.Plus s₂ t s₂' ∧ Match s₁' s₂') ∨
      (measure s₁' < measure s₁ ∧ t = [] ∧ Match s₁' s₂)) :
    FSim L₁ L₂ :=
  ofStarWf Match (InvImage (· < ·) measure) (InvImage.wf measure Nat.lt_wfRel.wf) initial final
    fun s₁ t s₁' h s₂ hm => by
      rcases simulation s₁ t s₁' h s₂ hm with ⟨s₂', hp, hm'⟩ | ⟨hlt, rfl, hm'⟩
      · exact ⟨s₂', .inl hp, hm'⟩
      · exact ⟨s₂, .inr ⟨.refl s₂, hlt⟩, hm'⟩

/-- A forward simulation in which every transition of `L₁` is matched by one or
more transitions of `L₂`. -/
def ofPlus (Match : L₁.State → L₂.State → Prop)
    (initial : ∀ s₁, L₁.initial s₁ → ∃ s₂, L₂.initial s₂ ∧ Match s₁ s₂)
    (final : ∀ s₁ s₂ r, Match s₁ s₂ → L₁.final s₁ r → L₂.final s₂ r)
    (simulation : ∀ s₁ t s₁', L₁.step s₁ t s₁' → ∀ s₂, Match s₁ s₂ →
      ∃ s₂', L₂.Plus s₂ t s₂' ∧ Match s₁' s₂') :
    FSim L₁ L₂ :=
  ofStar Match (fun _ => 0) initial final fun s₁ t s₁' h s₂ hm =>
    .inl (simulation s₁ t s₁' h s₂ hm)

/-- A lock-step forward simulation: every transition of `L₁` is matched by
exactly one transition of `L₂`. -/
def ofStep (Match : L₁.State → L₂.State → Prop)
    (initial : ∀ s₁, L₁.initial s₁ → ∃ s₂, L₂.initial s₂ ∧ Match s₁ s₂)
    (final : ∀ s₁ s₂ r, Match s₁ s₂ → L₁.final s₁ r → L₂.final s₂ r)
    (simulation : ∀ s₁ t s₁', L₁.step s₁ t s₁' → ∀ s₂, Match s₁ s₂ →
      ∃ s₂', L₂.step s₂ t s₂' ∧ Match s₁' s₂') :
    FSim L₁ L₂ :=
  ofPlus Match initial final fun s₁ t s₁' h s₂ hm =>
    let ⟨s₂', hst, hm'⟩ := simulation s₁ t s₁' h s₂ hm
    ⟨s₂', .one hst, hm'⟩

/-! ### Simulation of sequences of transitions -/

/-- A sequence of transitions of `L₁` is matched by one or more transitions of
`L₂`, or by zero or more if the index does not increase. -/
theorem simulation_star_order (S : FSim L₁ L₂) {s₁ s₁' : L₁.State} {t : Trace Event}
    (h : L₁.Star s₁ t s₁') {i : S.Index} {s₂ : L₂.State} (hm : S.Match i s₁ s₂) :
    ∃ i' s₂', (L₂.Plus s₂ t s₂' ∨ (L₂.Star s₂ t s₂' ∧ ReflTransGen S.order i' i)) ∧
      S.Match i' s₁' s₂' := by
  induction h generalizing i s₂ with
  | refl => exact ⟨i, s₂, .inr ⟨.refl s₂, .refl⟩, hm⟩
  | step hst _ ht ih =>
    subst ht
    obtain ⟨j, s₂'', hst₂, hm''⟩ := S.simulation _ _ _ hst i s₂ hm
    obtain ⟨i', s₂', hst₂', hm'⟩ := ih hm''
    refine ⟨i', s₂', ?_, hm'⟩
    rcases hst₂ with hp | ⟨hs, hj⟩
    · rcases hst₂' with hp' | ⟨hs', _⟩
      · exact .inl (hp.trans hp')
      · exact .inl (hp.trans_star hs')
    · rcases hst₂' with hp' | ⟨hs', hi'⟩
      · exact .inl (hs.trans_plus hp')
      · exact .inr ⟨hs.trans hs', hi'.tail hj⟩

/-- A sequence of transitions of `L₁` is matched by a sequence of transitions of
`L₂`. -/
theorem simulation_star (S : FSim L₁ L₂) {s₁ s₁' : L₁.State} {t : Trace Event}
    (h : L₁.Star s₁ t s₁') {i : S.Index} {s₂ : L₂.State} (hm : S.Match i s₁ s₂) :
    ∃ i' s₂', L₂.Star s₂ t s₂' ∧ S.Match i' s₁' s₂' := by
  obtain ⟨i', s₂', hst | ⟨hst, _⟩, hm'⟩ := S.simulation_star_order h hm
  · exact ⟨i', s₂', hst.star, hm'⟩
  · exact ⟨i', s₂', hst, hm'⟩

/-- A nonempty sequence of transitions of `L₁` is matched by one or more
transitions of `L₂`, or by zero or more if the index decreases. -/
theorem simulation_plus (S : FSim L₁ L₂) {s₁ s₁' : L₁.State} {t : Trace Event}
    (h : L₁.Plus s₁ t s₁') {i : S.Index} {s₂ : L₂.State} (hm : S.Match i s₁ s₂) :
    ∃ i' s₂', (L₂.Plus s₂ t s₂' ∨ (L₂.Star s₂ t s₂' ∧ Relation.TransGen S.order i' i)) ∧
      S.Match i' s₁' s₂' := by
  obtain ⟨hst, hrest, rfl⟩ := h
  obtain ⟨j, s₂'', hst₂, hm''⟩ := S.simulation _ _ _ hst i s₂ hm
  obtain ⟨i', s₂', hst₂', hm'⟩ := S.simulation_star_order hrest hm''
  refine ⟨i', s₂', ?_, hm'⟩
  rcases hst₂ with hp | ⟨hs, hj⟩
  · rcases hst₂' with hp' | ⟨hs', _⟩
    · exact .inl (hp.trans hp')
    · exact .inl (hp.trans_star hs')
  · rcases hst₂' with hp' | ⟨hs', hi'⟩
    · exact .inl (hs.trans_plus hp')
    · exact .inr ⟨hs.trans hs', hi'.transGen_tail hj⟩

/-! ### Composition -/

/-- Forward simulations compose. -/
def comp (S₁₂ : FSim L₁ L₂) (S₂₃ : FSim L₂ L₃) : FSim L₁ L₃ where
  Index := S₂₃.Index × S₁₂.Index
  order := Prod.Lex (Relation.TransGen S₂₃.order) S₁₂.order
  wf := (Prod.lex ⟨_, S₂₃.wf.transGen⟩ ⟨_, S₁₂.wf⟩).wf
  Match p s₁ s₃ := ∃ s₂, S₁₂.Match p.2 s₁ s₂ ∧ S₂₃.Match p.1 s₂ s₃
  initial s₁ h := by
    obtain ⟨i, s₂, h₂, hm₁₂⟩ := S₁₂.initial s₁ h
    obtain ⟨j, s₃, h₃, hm₂₃⟩ := S₂₃.initial s₂ h₂
    exact ⟨(j, i), s₃, h₃, s₂, hm₁₂, hm₂₃⟩
  final _ s₁ s₃ r hm h := by
    obtain ⟨s₂, hm₁₂, hm₂₃⟩ := hm
    exact S₂₃.final _ _ _ _ hm₂₃ (S₁₂.final _ _ _ _ hm₁₂ h)
  simulation s₁ t s₁' h p s₃ hm := by
    obtain ⟨j, i⟩ := p
    obtain ⟨s₂, hm₁₂, hm₂₃⟩ := hm
    obtain ⟨i', s₂', hst₂, hm₁₂'⟩ := S₁₂.simulation _ _ _ h i s₂ hm₁₂
    -- If `L₂` makes at least one transition, simulate it in `L₃`.
    have plus_case : L₂.Plus s₂ t s₂' → ∃ p' s₃',
        (L₃.Plus s₃ t s₃' ∨ (L₃.Star s₃ t s₃' ∧
          Prod.Lex (Relation.TransGen S₂₃.order) S₁₂.order p' (j, i))) ∧
        ∃ s₂, S₁₂.Match p'.2 s₁' s₂ ∧ S₂₃.Match p'.1 s₂ s₃' := by
      intro hp
      obtain ⟨j', s₃', hst₃, hm₂₃'⟩ := S₂₃.simulation_plus hp hm₂₃
      refine ⟨(j', i'), s₃', ?_, s₂', hm₁₂', hm₂₃'⟩
      rcases hst₃ with hp₃ | ⟨hs₃, hj⟩
      · exact .inl hp₃
      · exact .inr ⟨hs₃, .left _ _ hj⟩
    rcases hst₂ with hp | ⟨hs, hi⟩
    · exact plus_case hp
    · rcases hs.inv with ⟨rfl, rfl⟩ | hp
      · exact ⟨(j, i'), s₃, .inr ⟨.refl s₃, .right _ hi⟩, s₂, hm₁₂', hm₂₃⟩
      · exact plus_case hp

end FSim

theorem ForwardSimulation.trans {L₁ L₂ L₃ : Semantics Event Result}
    (h₁₂ : ForwardSimulation L₁ L₂) (h₂₃ : ForwardSimulation L₂ L₃) :
    ForwardSimulation L₁ L₃ :=
  let ⟨S₁₂⟩ := h₁₂
  let ⟨S₂₃⟩ := h₂₃
  ⟨S₁₂.comp S₂₃⟩

section BackwardComposition

/-! ## Composition of backward simulations -/

namespace Semantics.Star

variable {L : Semantics Event Result}

/-- A sequence of transitions emitting exactly one event consists of silent
transitions, one transition emitting the event, and silent transitions. -/
theorem split_single {s s' : L.State} {t : Trace Event} (h : L.Star s t s')
    (hlen : t.length = 1) :
    ∃ x y, L.Star s [] x ∧ L.step x t y ∧ L.Star y [] s' := by
  induction h with
  | refl => simp at hlen
  | @step s₁ s₂ s₃ t₁ t₂ t hst hrest ht ih =>
    subst ht
    rw [List.length_append] at hlen
    rcases Nat.eq_zero_or_pos t₁.length with h₁ | h₁
    · -- The first transition is silent: the event comes later.
      rw [List.length_eq_zero_iff] at h₁
      subst h₁
      obtain ⟨x, y, hx, hxy, hy⟩ := ih (by simpa using hlen)
      exact ⟨x, y, .step hst hx rfl, by simpa using hxy, hy⟩
    · -- The first transition emits the event: the rest is silent.
      have h₂ : t₂ = [] := List.length_eq_zero_iff.mp (by omega)
      subst h₂
      exact ⟨s₁, s₂, .refl s₁, by simpa using hst, hrest⟩

end Semantics.Star

namespace BSim

variable {L₁ L₂ L₃ : Semantics Event Result}

/-- An alternative form of the simulation diagram: a transition of `L₂` is
matched by one or more transitions of `L₁`, or by none if it is silent and the
index decreases. -/
theorem simulation' (S : BSim L₁ L₂) {s₂ s₂' : L₂.State} {t : Trace Event}
    (h : L₂.step s₂ t s₂') {i : S.Index} {s₁ : L₁.State} (hm : S.Match i s₁ s₂)
    (hs : L₁.Safe s₁) :
    (∃ i' s₁', L₁.Plus s₁ t s₁' ∧ S.Match i' s₁' s₂') ∨
      (∃ i', S.order i' i ∧ t = [] ∧ S.Match i' s₁ s₂') := by
  obtain ⟨i', s₁', hst | ⟨hst, hi⟩, hm'⟩ := S.simulation s₂ t s₂' h i s₁ hm hs
  · exact .inl ⟨i', s₁', hst, hm'⟩
  · rcases hst.inv with ⟨rfl, rfl⟩ | hp
    · exact .inr ⟨i', hi, rfl, hm'⟩
    · exact .inl ⟨i', s₁', hp, hm'⟩

/-- Silent sequences of transitions of `L₂` from a state matching a safe state
are matched by silent sequences of transitions of `L₁`. -/
theorem simulation_star_nil (S : BSim L₁ L₂) {s₂ s₂' : L₂.State} (h : L₂.Star s₂ [] s₂')
    {i : S.Index} {s₁ : L₁.State} (hm : S.Match i s₁ s₂) (hs : L₁.Safe s₁) :
    ∃ i' s₁', L₁.Star s₁ [] s₁' ∧ S.Match i' s₁' s₂' := by
  suffices ∀ {t}, L₂.Star s₂ t s₂' → t = [] → ∀ {i s₁}, S.Match i s₁ s₂ → L₁.Safe s₁ →
      ∃ i' s₁', L₁.Star s₁ [] s₁' ∧ S.Match i' s₁' s₂' from this h rfl hm hs
  clear h hm hs
  intro t h ht
  induction h with
  | refl => exact fun hm _ => ⟨_, _, .refl _, hm⟩
  | step hst _ ht' ih =>
    intro i s₁ hm hs
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp (ht' ▸ ht)
    obtain ⟨i', s₁', hst₁, hm'⟩ := S.simulation _ _ _ hst i s₁ hm hs
    have hst₁ : L₁.Star s₁ [] s₁' := by
      rcases hst₁ with hp | ⟨hst₁, _⟩
      · exact hp.star
      · exact hst₁
    obtain ⟨i'', s₁'', hst₁', hm''⟩ := ih rfl hm' (hs.star hst₁)
    exact ⟨i'', s₁'', hst₁.trans hst₁', hm''⟩

/-- States of `L₂` matching safe states of `L₁` are safe. -/
theorem safe (S : BSim L₁ L₂) {i : S.Index} {s₁ : L₁.State} {s₂ : L₂.State}
    (hm : S.Match i s₁ s₂) (hs : L₁.Safe s₁) : L₂.Safe s₂ := by
  intro s₂' hst
  obtain ⟨i', s₁', hst₁, hm'⟩ := S.simulation_star_nil hst hm hs
  exact S.progress i' s₁' s₂' hm' (hs.star hst₁)

/-- Silent sequences of transitions of `L₂` are matched by one or more silent
transitions of `L₁`, or by none if the index does not increase. -/
theorem simulation_star_nil_order (S : BSim L₁ L₂) {s₂ s₂' : L₂.State}
    (h : L₂.Star s₂ [] s₂') {i : S.Index} {s₁ : L₁.State} (hm : S.Match i s₁ s₂)
    (hs : L₁.Safe s₁) :
    (∃ i' s₁', L₁.Plus s₁ [] s₁' ∧ S.Match i' s₁' s₂') ∨
      (∃ i', ReflTransGen S.order i' i ∧ S.Match i' s₁ s₂') := by
  suffices ∀ {t}, L₂.Star s₂ t s₂' → t = [] → ∀ {i s₁}, S.Match i s₁ s₂ → L₁.Safe s₁ →
      (∃ i' s₁', L₁.Plus s₁ [] s₁' ∧ S.Match i' s₁' s₂') ∨
        (∃ i', ReflTransGen S.order i' i ∧ S.Match i' s₁ s₂') from
    this h rfl hm hs
  clear h hm hs
  intro t h ht
  induction h with
  | refl => exact fun hm _ => .inr ⟨_, .refl, hm⟩
  | step hst hrest ht' ih =>
    intro i s₁ hm hs
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp (ht' ▸ ht)
    rcases S.simulation' hst hm hs with ⟨i', s₁', hp, hm'⟩ | ⟨i', hi, -, hm'⟩
    · -- `L₁` makes progress: simulate the rest by a silent sequence.
      obtain ⟨i'', s₁'', hst₁, hm''⟩ := S.simulation_star_nil hrest hm' (hs.star hp.star)
      exact .inl ⟨i'', s₁'', by simpa using hp.trans_star hst₁, hm''⟩
    · -- `L₁` stutters: the index decreases.
      rcases ih rfl hm' hs with h' | ⟨i'', hi', hm''⟩
      · exact .inl h'
      · exact .inr ⟨i'', hi'.tail hi, hm''⟩

/-- Nonempty silent sequences of transitions of `L₂` are matched by one or more
silent transitions of `L₁`, or by none if the index decreases. -/
theorem simulation_plus_nil (S : BSim L₁ L₂) {s₂ s₂' : L₂.State}
    (h : L₂.Plus s₂ [] s₂') {i : S.Index} {s₁ : L₁.State} (hm : S.Match i s₁ s₂)
    (hs : L₁.Safe s₁) :
    (∃ i' s₁', L₁.Plus s₁ [] s₁' ∧ S.Match i' s₁' s₂') ∨
      (∃ i', Relation.TransGen S.order i' i ∧ S.Match i' s₁ s₂') := by
  obtain ⟨hst, hrest, ht⟩ := h
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp ht.symm
  rcases S.simulation' hst hm hs with ⟨i', s₁', hp, hm'⟩ | ⟨i', hi, -, hm'⟩
  · obtain ⟨i'', s₁'', hst₁, hm''⟩ := S.simulation_star_nil hrest hm' (hs.star hp.star)
    exact .inl ⟨i'', s₁'', by simpa using hp.trans_star hst₁, hm''⟩
  · rcases S.simulation_star_nil_order hrest hm' hs with h' | ⟨i'', hi', hm''⟩
    · exact .inl h'
    · exact .inr ⟨i'', hi'.transGen_tail hi, hm''⟩

/-! ### Composition -/

section Comp

variable (S₁₂ : BSim L₁ L₂) (S₂₃ : BSim L₂ L₃)

/-- The matching relation of the composition: an `L₁` state matches an `L₂`
state, which can reach by silent transitions an `L₂` state matching the `L₃`
state.  The intermediate silent transitions are needed because a transition of
`L₃` may correspond to several transitions of `L₂`, only some of which are
simulated by `L₁` so far. -/
def CompMatch (p : S₁₂.Index × S₂₃.Index) (s₁ : L₁.State) (s₃ : L₃.State) : Prop :=
  ∃ s₂x s₂y, S₁₂.Match p.1 s₁ s₂x ∧ L₂.Star s₂x [] s₂y ∧ S₂₃.Match p.2 s₂y s₃

/-- The order of the composition: lexicographic, with the transitive closure of
the order of `S₁₂` first. -/
def CompOrder : S₁₂.Index × S₂₃.Index → S₁₂.Index × S₂₃.Index → Prop :=
  Prod.Lex (Relation.TransGen S₁₂.order) S₂₃.order

variable {S₁₂ S₂₃}

theorem compMatch_at {i₁ : S₁₂.Index} {i₂ : S₂₃.Index} {s₁ : L₁.State} {s₂ : L₂.State}
    {s₃ : L₃.State} (hm₁ : S₁₂.Match i₁ s₁ s₂) (hm₂ : S₂₃.Match i₂ s₂ s₃) :
    CompMatch S₁₂ S₂₃ (i₁, i₂) s₁ s₃ :=
  ⟨s₂, s₂, hm₁, .refl s₂, hm₂⟩

/-- The simulation diagram of the composition, for states matched without
intermediate silent transitions of `L₂`. -/
theorem comp_simulation_at (h₃ : L₃.SingleEvents) {s₃ s₃' : L₃.State} {t : Trace Event}
    (h : L₃.step s₃ t s₃') {i₁ : S₁₂.Index} {i₂ : S₂₃.Index} {s₁ : L₁.State}
    {s₂ : L₂.State} (hm₁ : S₁₂.Match i₁ s₁ s₂) (hm₂ : S₂₃.Match i₂ s₂ s₃)
    (hs : L₁.Safe s₁) :
    ∃ p' s₁', (L₁.Plus s₁ t s₁' ∨ (L₁.Star s₁ t s₁' ∧ CompOrder S₁₂ S₂₃ p' (i₁, i₂))) ∧
      CompMatch S₁₂ S₂₃ p' s₁' s₃' := by
  rcases S₂₃.simulation' h hm₂ (S₁₂.safe hm₁ hs) with
    ⟨i₂', s₂', hp₂, hm₂'⟩ | ⟨i₂', hi₂, rfl, hm₂'⟩
  · -- `L₂` makes one or more transitions.
    rcases Nat.lt_or_ge t.length 1 with hlen | hlen
    · -- They are silent.
      obtain rfl : t = [] := List.length_eq_zero_iff.mp (by omega)
      rcases S₁₂.simulation_plus_nil hp₂ hm₁ hs with ⟨i₁', s₁', hp₁, hm₁'⟩ | ⟨i₁', hi₁, hm₁'⟩
      · exact ⟨(i₁', i₂'), s₁', .inl hp₁, compMatch_at hm₁' hm₂'⟩
      · exact ⟨(i₁', i₂'), s₁, .inr ⟨.refl s₁, .left _ _ hi₁⟩, compMatch_at hm₁' hm₂'⟩
    · -- They emit one event: split them into silent transitions, the transition
      -- emitting the event, and silent transitions, which are only simulated
      -- by `L₁` later (hence the intermediate states in `CompMatch`).
      obtain ⟨x, y, hx, hxy, hy⟩ := hp₂.star.split_single (Nat.le_antisymm (h₃ h) hlen)
      obtain ⟨i₁', s₁x, hst₁, hm₁'⟩ := S₁₂.simulation_star_nil hx hm₁ hs
      rcases S₁₂.simulation' hxy hm₁' (hs.star hst₁) with
        ⟨i₁'', s₁y, hp₁, hm₁''⟩ | ⟨_, _, rfl, _⟩
      · exact ⟨(i₁'', i₂'), s₁y, .inl (by simpa using hst₁.trans_plus hp₁),
          y, s₂', hm₁'', hy, hm₂'⟩
      · simp at hlen
  · -- `L₂` stutters.
    exact ⟨(i₁, i₂'), s₁, .inr ⟨.refl s₁, .right _ hi₂⟩, compMatch_at hm₁ hm₂'⟩

/-- The simulation diagram of the composition. -/
theorem comp_simulation (h₃ : L₃.SingleEvents) {s₃ s₃' : L₃.State} {t : Trace Event}
    (h : L₃.step s₃ t s₃') {p : S₁₂.Index × S₂₃.Index} {s₁ : L₁.State}
    (hm : CompMatch S₁₂ S₂₃ p s₁ s₃) (hs : L₁.Safe s₁) :
    ∃ p' s₁', (L₁.Plus s₁ t s₁' ∨ (L₁.Star s₁ t s₁' ∧ CompOrder S₁₂ S₂₃ p' p)) ∧
      CompMatch S₁₂ S₂₃ p' s₁' s₃' := by
  obtain ⟨i₁, i₂⟩ := p
  obtain ⟨s₂x, s₂y, hm₁, hst₂, hm₂⟩ := hm
  rcases hst₂.inv with ⟨rfl, -⟩ | hp₂
  · exact comp_simulation_at h₃ h hm₁ hm₂ hs
  · -- First simulate the pending silent transitions of `L₂`.
    rcases S₁₂.simulation_plus_nil hp₂ hm₁ hs with ⟨i₁', s₁', hp₁, hm₁'⟩ | ⟨i₁', hi₁, hm₁'⟩
    · obtain ⟨p', s₁'', hst, hm'⟩ := comp_simulation_at h₃ h hm₁' hm₂ (hs.star hp₁.star)
      have hst : L₁.Star s₁' t s₁'' := by
        rcases hst with hp | ⟨hst, _⟩
        · exact hp.star
        · exact hst
      exact ⟨p', s₁'', .inl (by simpa using hp₁.trans_star hst), hm'⟩
    · obtain ⟨p', s₁'', hst, hm'⟩ := comp_simulation_at h₃ h hm₁' hm₂ hs
      refine ⟨p', s₁'', ?_, hm'⟩
      rcases hst with hp | ⟨hst, hp'⟩
      · exact .inl hp
      · refine .inr ⟨hst, ?_⟩
        -- `p'` is below `(i₁', i₂)`, which is below `(i₁, i₂)`.
        cases hp' with
        | left _ _ h' => exact .left _ _ (h'.trans hi₁)
        | right _ h' => exact .left _ _ hi₁

end Comp

/-- Backward simulations compose, provided that the transitions of the last
semantics emit at most one event each. -/
def comp (h₃ : L₃.SingleEvents) (S₁₂ : BSim L₁ L₂) (S₂₃ : BSim L₂ L₃) : BSim L₁ L₃ where
  Index := S₁₂.Index × S₂₃.Index
  order := CompOrder S₁₂ S₂₃
  wf := (Prod.lex ⟨_, S₁₂.wf.transGen⟩ ⟨_, S₂₃.wf⟩).wf
  Match := CompMatch S₁₂ S₂₃
  initialExists s₁ h := by
    obtain ⟨s₂, h₂⟩ := S₁₂.initialExists s₁ h
    exact S₂₃.initialExists s₂ h₂
  initial s₁ s₃ h₁ h₃ := by
    obtain ⟨s₂, h₂⟩ := S₁₂.initialExists s₁ h₁
    obtain ⟨i₂, s₂', h₂', hm₂⟩ := S₂₃.initial s₂ s₃ h₂ h₃
    obtain ⟨i₁, s₁', h₁', hm₁⟩ := S₁₂.initial s₁ s₂' h₁ h₂'
    exact ⟨(i₁, i₂), s₁', h₁', compMatch_at hm₁ hm₂⟩
  final p s₁ s₃ r hm hs h := by
    obtain ⟨s₂x, s₂y, hm₁, hst₂, hm₂⟩ := hm
    obtain ⟨s₂', hst₂', hf₂⟩ :=
      S₂₃.final p.2 s₂y s₃ r hm₂ ((S₁₂.safe hm₁ hs).star hst₂) h
    obtain ⟨i₁', s₁', hst₁, hm₁'⟩ :=
      S₁₂.simulation_star_nil (by simpa using hst₂.trans hst₂') hm₁ hs
    obtain ⟨s₁'', hst₁', hf₁⟩ := S₁₂.final i₁' s₁' s₂' r hm₁' (hs.star hst₁) hf₂
    exact ⟨s₁'', by simpa using hst₁.trans hst₁', hf₁⟩
  progress p s₁ s₃ hm hs := by
    obtain ⟨s₂x, s₂y, hm₁, hst₂, hm₂⟩ := hm
    exact S₂₃.progress p.2 s₂y s₃ hm₂ ((S₁₂.safe hm₁ hs).star hst₂)
  simulation _ _ _ h _ _ hm hs := comp_simulation h₃ h hm hs

end BSim

/-- Backward simulations compose, provided that the transitions of the last
semantics emit at most one event each. -/
theorem BackwardSimulation.trans {L₁ L₂ L₃ : Semantics Event Result} (h₃ : L₃.SingleEvents)
    (h₁₂ : BackwardSimulation L₁ L₂) (h₂₃ : BackwardSimulation L₂ L₃) :
    BackwardSimulation L₁ L₃ :=
  let ⟨S₁₂⟩ := h₁₂
  let ⟨S₂₃⟩ := h₂₃
  ⟨S₁₂.comp h₃ S₂₃⟩

end BackwardComposition

section ForwardToBackward

/-! ## From forward to backward simulations

A forward simulation from a receptive semantics `L₁` to a determinate semantics
`L₂` can be turned into a backward simulation (CompCert's section
`FORWARD_TO_BACKWARD` in `common/Smallstep.v`).
-/



namespace Semantics

variable (L : Semantics Event Result)

/-- Exactly `n` transitions; the traces are concatenated. -/
inductive StarN : Nat → L.State → Trace Event → L.State → Prop where
  | refl (s : L.State) : StarN 0 s [] s
  | step {n : Nat} {s₁ s₂ s₃ : L.State} {t₁ t₂ t : Trace Event} :
      L.step s₁ t₁ s₂ → StarN n s₂ t₂ s₃ → t = t₁ ++ t₂ → StarN (n + 1) s₁ t s₃

variable {L}

theorem Star.starN {s s' : L.State} {t : Trace Event} (h : L.Star s t s') :
    ∃ n, L.StarN n s t s' := by
  induction h with
  | refl s => exact ⟨0, .refl s⟩
  | step hs _ ht ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .step hs hn ht⟩

theorem StarN.star {n : Nat} {s s' : L.State} {t : Trace Event} (h : L.StarN n s t s') :
    L.Star s t s' := by
  induction h with
  | refl s => exact .refl s
  | step hs _ ht ih => exact .step hs ih ht

namespace Determinate

variable {ME : Event → Event → Prop} (hd : L.Determinate ME)
include hd

theorem step_match {s s₁ s₂ : L.State} {t₁ t₂ : Trace Event}
    (h₁ : L.step s t₁ s₁) (h₂ : L.step s t₂ s₂) : MatchTraces ME t₁ t₂ :=
  (hd.determ h₁ h₂).1

theorem step_eq {s s₁ s₂ : L.State} {t : Trace Event}
    (h₁ : L.step s t s₁) (h₂ : L.step s t s₂) : s₁ = s₂ :=
  (hd.determ h₁ h₂).2 rfl

/-- Two transitions from the same state are either both silent, and then lead to
the same state, or both non-silent with matching traces. -/
theorem silent_or_match {s s₁ s₂ : L.State} {t₁ t₂ : Trace Event}
    (h₁ : L.step s t₁ s₁) (h₂ : L.step s t₂ s₂) :
    (t₁ = [] ∧ t₂ = [] ∧ s₁ = s₂) ∨ (t₁ ≠ [] ∧ t₂ ≠ [] ∧ MatchTraces ME t₁ t₂) := by
  have hm := hd.step_match h₁ h₂
  cases t₁ with
  | nil =>
    cases hm
    exact .inl ⟨rfl, rfl, hd.step_eq h₁ h₂⟩
  | cons e t₁ =>
    cases t₂ with
    | nil => cases hm
    | cons e' t₂ => exact .inr ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, hm⟩

/-- If `s` reaches `s₁` silently and `s₁` can make a non-silent transition with
trace `t`, then every sequence of transitions from `s` with trace `t` passes
through `s₁`. -/
theorem star_of_silent {s s₁ s₂ s₃ : L.State} {t : Trace Event} (h₀ : L.Star s [] s₁)
    (hst : L.step s₁ t s₂) (ht : t ≠ []) (h : L.Star s t s₃) : L.Star s₁ t s₃ := by
  have key : ∀ {s u s₁}, L.Star s u s₁ → u = [] → ∀ {s₂ s₃}, L.step s₁ t s₂ →
      L.Star s t s₃ → L.Star s₁ t s₃ := by
    intro s u s₁ h₀
    induction h₀ with
    | refl => exact fun _ _ _ _ h => h
    | step hs₁ _ hu ih =>
      intro hnil s₂ s₃ hst h
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp (hu.symm.trans hnil)
      cases h with
      | refl => exact absurd rfl ht
      | step hs' hrest ht' =>
        rcases hd.silent_or_match hs₁ hs' with ⟨-, rfl, rfl⟩ | ⟨h, -, -⟩
        · exact ih rfl hst (by simpa [ht'] using hrest)
        · exact absurd rfl h
  exact key h₀ rfl hst h

end Determinate

end Semantics

/-! ### The construction -/

namespace F2B

variable {L₁ L₂ : Semantics Event Result} {ME : Event → Event → Prop}

/-- A trace of length at most one cannot be split into two nonempty traces. -/
theorem nil_or_nil_of_length {t₁ t₂ : Trace Event} (h : (t₁ ++ t₂).length ≤ 1) :
    t₁ = [] ∨ t₂ = [] := by
  cases t₁ with
  | nil => exact .inl rfl
  | cons a t₁ =>
    cases t₂ with
    | nil => exact .inr rfl
    | cons b t₂ => simp at h

/-- Indices of the backward simulation.  `before n`: the target is in the middle
of the silent transitions preceding a non-silent one that the source has not
performed yet, `n` target transitions away from it.  `after n`: the source has
performed its transition, and the target needs `n` more silent transitions to
catch up. -/
inductive Index where
  | before (n : Nat)
  | after (n : Nat)

/-- The order on indices: the distance decreases, or we switch from `after` to
`before`. -/
inductive Order : Index → Index → Prop where
  | before {n n' : Nat} : n' < n → Order (.before n') (.before n)
  | after {n n' : Nat} : n' < n → Order (.after n') (.after n)
  | switch {n n' : Nat} : Order (.before n') (.after n)

theorem order_wf : WellFounded Order := by
  have hb : ∀ n, Acc Order (.before n) := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      exact .intro _ fun y hy => by
        cases hy with
        | before h => exact ih _ h
  have ha : ∀ n, Acc Order (.after n) := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      exact .intro _ fun y hy => by
        cases hy with
        | after h => exact ih _ h
        | switch => exact hb _
  exact ⟨fun i => by cases i with | before n => exact hb n | after n => exact ha n⟩

theorem plus_inv {L : Semantics Event Result} {s s' : L.State} {t : Trace Event}
    (h : L.Plus s t s') : ∃ t₁ s₁ t₂, L.step s t₁ s₁ ∧ L.Star s₁ t₂ s' ∧ t = t₁ ++ t₂ := by
  cases h with
  | step h₁ h₂ ht => exact ⟨_, _, _, h₁, h₂, ht⟩

/-- In a determinate semantics, if `s₂` can make a non-silent transition with a
trace of length at most one to `s₂'`, then every sequence of transitions with
that trace from `s₂` continues silently from `s₂'`. -/
theorem catch_up (h₂ : L₂.Determinate ME) {s₂ s₂' z s₃ : L₂.State} {t ta tb : Trace Event}
    (hst : L₂.step s₂ t s₂') (ht : t ≠ []) (hl : t.length ≤ 1)
    (hza : L₂.step s₂ ta z) (hz : L₂.Star z tb s₃) (htt : t = ta ++ tb) :
    L₂.Star s₂' [] s₃ := by
  subst htt
  rcases nil_or_nil_of_length hl with rfl | rfl
  · rcases h₂.silent_or_match hza hst with ⟨-, h, -⟩ | ⟨h, -, -⟩
    · exact absurd h ht
    · exact absurd rfl h
  · rw [List.append_nil] at hst
    obtain rfl := h₂.step_eq hza hst
    exact hz

variable (S : FSim L₁ L₂)

/-- What the forward simulation says about a safe source state `s₁` related to
`s₂`: after silent transitions, either the source is final (and then so is the
target), or the source makes a transition matched by one or more target
transitions. -/
inductive Transitions : L₁.State → L₂.State → Prop where
  | final {s₁ s₂ s₁' r} :
      L₁.Star s₁ [] s₁' → L₁.final s₁' r → L₂.final s₂ r → Transitions s₁ s₂
  | step {s₁ s₂ s₁' t s₁'' s₂' i' i''} :
      L₁.Star s₁ [] s₁' → L₁.step s₁' t s₁'' → L₂.Plus s₂ t s₂' →
      S.Match i' s₁' s₂ → S.Match i'' s₁'' s₂' → Transitions s₁ s₂

/-- Stuttering steps of the forward simulation cannot go on forever, so a safe
source state eventually makes progress in the target. -/
theorem progress {i : S.Index} {s₁ : L₁.State} {s₂ : L₂.State}
    (hm : S.Match i s₁ s₂) (hs : L₁.Safe s₁) : Transitions S s₁ s₂ := by
  induction i using S.wf.induction generalizing s₁ s₂ with
  | _ i ih =>
    rcases hs s₁ (.refl s₁) with ⟨r, hr⟩ | ⟨t, s₁', hst⟩
    · exact .final (.refl s₁) hr (S.final _ _ _ _ hm hr)
    · obtain ⟨i', s₂', hst₂, hm'⟩ := S.simulation _ _ _ hst i s₂ hm
      rcases hst₂ with hp | ⟨hs₂, hi⟩
      · exact .step (.refl s₁) hst hp hm hm'
      · rcases hs₂.inv with ⟨rfl, rfl⟩ | hp
        · cases ih i' hi hm' (hs.star (.one hst)) with
          | final h₀ hr hr₂ => exact .final (.step hst h₀ rfl) hr hr₂
          | step h₀ hst' hp' hm₁ hm₂ => exact .step (.step hst h₀ rfl) hst' hp' hm₁ hm₂
        · exact .step (.refl s₁) hst hp hm hm'

/-- A non-silent source transition is matched by one or more target transitions. -/
theorem plus_of_nonsilent {s₁ s₁' : L₁.State} {t : Trace Event} (h : L₁.step s₁ t s₁')
    (ht : t ≠ []) {i : S.Index} {s₂ : L₂.State} (hm : S.Match i s₁ s₂) :
    ∃ i' s₂', L₂.Plus s₂ t s₂' ∧ S.Match i' s₁' s₂' := by
  obtain ⟨i', s₂', hst | ⟨hst, -⟩, hm'⟩ := S.simulation _ _ _ h i s₂ hm
  · exact ⟨i', s₂', hst, hm'⟩
  · rcases hst.inv with ⟨-, rfl⟩ | hp
    · exact absurd rfl ht
    · exact ⟨i', s₂', hp, hm'⟩

/-- The relation of the backward simulation. -/
inductive Match : Index → L₁.State → L₂.State → Prop where
  /-- The states are related by the forward simulation. -/
  | matched {i s₁ s₂} : S.Match i s₁ s₂ → Match (.after 0) s₁ s₂
  /-- The source is about to make a non-silent transition with trace `t`; the
  target has made some of the silent transitions preceding the corresponding
  transition, and needs `n` more transitions to emit `t`. -/
  | before {s₁ t s₁' s₂b s₂ n s₂a i} :
      L₁.step s₁ t s₁' → t ≠ [] → L₂.Star s₂b [] s₂ → L₂.StarN n s₂ t s₂a →
      S.Match i s₁ s₂b → Match (.before n) s₁ s₂
  /-- The source has made its transition; the target needs `n + 1` more silent
  transitions to reach a state related by the forward simulation. -/
  | after {n s₂ s₂a s₁ i} :
      L₂.StarN (n + 1) s₂ [] s₂a → S.Match i s₁ s₂a → Match (.after (n + 1)) s₁ s₂

theorem Match.after' {n : Nat} {s₁ : L₁.State} {s₂ s₂a : L₂.State} {i : S.Index}
    (h : L₂.StarN n s₂ [] s₂a) (hm : S.Match i s₁ s₂a) : Match S (.after n) s₁ s₂ := by
  cases n with
  | zero =>
    cases h
    exact .matched hm
  | succ n => exact .after h hm

/-- The simulation diagram of the backward simulation. -/
theorem simulation (h₁ : L₁.Receptive ME) (h₂ : L₂.Determinate ME)
    {s₂ s₂' : L₂.State} {t : Trace Event} (hst : L₂.step s₂ t s₂')
    {i : Index} {s₁ : L₁.State} (hm : Match S i s₁ s₂) (hs : L₁.Safe s₁) :
    ∃ i' s₁', (L₁.Plus s₁ t s₁' ∨ (L₁.Star s₁ t s₁' ∧ Order i' i)) ∧ Match S i' s₁' s₂' := by
  cases hm with
  | matched hm =>
    cases progress S hm hs with
    | final _ _ hr₂ => exact absurd hst (h₂.finalNostep hr₂ _ _)
    | step h₀ hst₁ hp hm₁ hm₂ =>
      -- The source makes silent transitions to `s₁'`, then a transition to
      -- `s₁''`, matched by target transitions starting with `hst₂`.
      obtain ⟨ta, z, tb, hst₂, hrest, rfl⟩ := plus_inv hp
      rcases h₂.silent_or_match hst₂ hst with ⟨rfl, rfl, rfl⟩ | ⟨hne, hne', hmt⟩
      · -- The target transition is silent.
        by_cases htb : tb = []
        · -- So is the source transition: perform it now.
          subst htb
          obtain ⟨n, hn⟩ := hrest.starN
          exact ⟨.after n, _, .inl (by simpa using h₀.trans_plus (.one hst₁)),
            Match.after' S hn hm₂⟩
        · -- The source transition is not silent: postpone it.
          obtain ⟨n, hn⟩ := hrest.starN
          exact ⟨.before n, _, .inr ⟨h₀, .switch⟩, .before hst₁ htb (.one hst) hn hm₁⟩
      · -- The target transition is not silent, and neither is the source
        -- transition; by receptiveness, the source can emit the target's trace.
        rcases nil_or_nil_of_length (h₁.singleEvents hst₁) with h | rfl
        · exact absurd h hne
        rw [List.append_nil] at hst₁
        obtain ⟨s₁₃, hst₁'⟩ := h₁.receptive hst₁ hmt
        obtain ⟨i₃, s₂₃, hp', hm₃⟩ := plus_of_nonsilent S hst₁' hne' hm₁
        -- By determinacy, the target transitions matching `hst₁'` start with `hst`.
        obtain ⟨ta', z', tb', hza, hzrest, htt⟩ := plus_inv hp'
        obtain ⟨n, hn⟩ := (catch_up h₂ hst hne' (h₁.singleEvents hst₁') hza hzrest htt).starN
        exact ⟨.after n, s₁₃, .inl (by simpa using h₀.trans_plus (.one hst₁')),
          Match.after' S hn hm₃⟩
  | before hst₁ hne h₀ hn hmb =>
    cases hn with
    | refl => exact absurd rfl hne
    | step hx hxn hτ =>
      rcases h₂.silent_or_match hx hst with ⟨rfl, rfl, rfl⟩ | ⟨hne₁, hne₂, hmt⟩
      · -- The target makes one more silent transition: stay `before`.
        subst hτ
        exact ⟨.before _, s₁, .inr ⟨.refl s₁, .before (Nat.lt_succ_self _)⟩,
          .before hst₁ hne (h₀.right hst) hxn hmb⟩
      · -- The target emits its trace: the source performs the postponed
        -- transition, with the target's trace by receptiveness.
        subst hτ
        rcases nil_or_nil_of_length (h₁.singleEvents hst₁) with h | rfl
        · exact absurd h hne₁
        rw [List.append_nil] at hst₁
        obtain ⟨s₁₃, hst₁'⟩ := h₁.receptive hst₁ hmt
        obtain ⟨i₃, s₂₃, hp', hm₃⟩ := plus_of_nonsilent S hst₁' hne₂ hmb
        -- By determinacy, the target transitions matching `hst₁'` pass through
        -- `s₂` and start with `hst`.
        rcases (h₂.star_of_silent h₀ hst hne₂ hp'.star).inv with ⟨-, h⟩ | hp''
        · exact absurd h hne₂
        obtain ⟨ta', z', tb', hza, hzrest, htt⟩ := plus_inv hp''
        obtain ⟨n, hn⟩ := (catch_up h₂ hst hne₂ (h₁.singleEvents hst₁') hza hzrest htt).starN
        exact ⟨.after n, s₁₃, .inl (.one hst₁'), Match.after' S hn hm₃⟩
  | after hn hma =>
    cases hn with
    | step hx hxn hτ =>
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hτ.symm
      rcases h₂.silent_or_match hx hst with ⟨-, rfl, rfl⟩ | ⟨h, -, -⟩
      · -- The target catches up silently.
        exact ⟨.after _, s₁, .inr ⟨.refl s₁, .after (Nat.lt_succ_self _)⟩,
          Match.after' S hxn hma⟩
      · exact absurd rfl h

end F2B

variable {L₁ L₂ : Semantics Event Result} {ME : Event → Event → Prop}

/-- A forward simulation from a receptive semantics to a determinate semantics
(w.r.t. the same matching relation on events) yields a backward simulation. -/
def FSim.toBSim (S : FSim L₁ L₂) (h₁ : L₁.Receptive ME) (h₂ : L₂.Determinate ME) :
    BSim L₁ L₂ where
  Index := F2B.Index
  order := F2B.Order
  wf := F2B.order_wf
  Match := F2B.Match S
  initialExists s₁ h :=
    let ⟨_, s₂, hs₂, _⟩ := S.initial s₁ h
    ⟨s₂, hs₂⟩
  initial s₁ s₂ h hs₂ := by
    obtain ⟨i, s₂', hs₂', hm⟩ := S.initial s₁ h
    obtain rfl := h₂.initialDeterm hs₂ hs₂'
    exact ⟨.after 0, s₁, h, .matched hm⟩
  final i s₁ s₂ r hm hs hr := by
    cases hm with
    | matched hm =>
      cases F2B.progress S hm hs with
      | final h₀ hr₁ hr₂ => exact ⟨_, h₀, h₂.finalDeterm hr₂ hr ▸ hr₁⟩
      | step _ _ hp _ _ =>
        obtain ⟨hx, _, _⟩ := hp
        exact absurd hx (h₂.finalNostep hr _ _)
    | before _ hne _ hn _ =>
      cases hn with
      | refl => exact absurd rfl hne
      | step hx _ _ => exact absurd hx (h₂.finalNostep hr _ _)
    | after hn _ =>
      cases hn with
      | step hx _ _ => exact absurd hx (h₂.finalNostep hr _ _)
  progress i s₁ s₂ hm hs := by
    cases hm with
    | matched hm =>
      cases F2B.progress S hm hs with
      | final _ _ hr₂ => exact .inl ⟨_, hr₂⟩
      | step _ _ hp _ _ =>
        obtain ⟨hx, _, _⟩ := hp
        exact .inr ⟨_, _, hx⟩
    | before _ hne _ hn _ =>
      cases hn with
      | refl => exact absurd rfl hne
      | step hx _ _ => exact .inr ⟨_, _, hx⟩
    | after hn _ =>
      cases hn with
      | step hx _ _ => exact .inr ⟨_, _, hx⟩
  simulation _ _ _ hst _ _ hm hs := F2B.simulation S h₁ h₂ hst hm hs

/-- A forward simulation from a receptive semantics to a determinate semantics
(w.r.t. the same matching relation on events) implies a backward simulation. -/
theorem ForwardSimulation.toBackward (h : ForwardSimulation L₁ L₂) (h₁ : L₁.Receptive ME)
    (h₂ : L₂.Determinate ME) : BackwardSimulation L₁ L₂ :=
  let ⟨S⟩ := h
  ⟨S.toBSim h₁ h₂⟩

end ForwardToBackward

section Behaviors

/-! ## Preservation of behaviours -/

/-! ### Operations on behaviours -/

namespace Behavior

@[simp] theorem app_nil (b : Behavior Event Result) : app [] b = b := by
  cases b <;> simp [app]

theorem app_append (t₁ t₂ : Trace Event) (b : Behavior Event Result) :
    app (t₁ ++ t₂) b = app t₁ (app t₂ b) := by
  cases b <;> simp [app]

theorem app_eq_goesWrong {t t' : Trace Event} {b : Behavior Event Result}
    (h : app t b = goesWrong t') : ∃ u, b = goesWrong u ∧ t' = t ++ u := by
  cases b <;> simp_all [app]

theorem Improves.trans {b₁ b₂ b₃ : Behavior Event Result}
    (h₁₂ : Improves b₁ b₂) (h₂₃ : Improves b₂ b₃) : Improves b₁ b₃ := by
  rcases h₁₂ with rfl | ⟨t, rfl, b', rfl⟩
  · exact h₂₃
  rcases h₂₃ with rfl | ⟨t', h, b'', rfl⟩
  · exact .inr ⟨t, rfl, b', rfl⟩
  · obtain ⟨u, rfl, rfl⟩ := app_eq_goesWrong h
    exact .inr ⟨t, rfl, app u b'', app_append _ _ _⟩

theorem Improves.app {b₁ b₂ : Behavior Event Result} (t : Trace Event)
    (h : Improves b₁ b₂) : Improves (b₁.app t) (b₂.app t) := by
  rcases h with rfl | ⟨t', rfl, b', rfl⟩
  · exact .refl _
  · exact .inr ⟨t ++ t', rfl, b', (app_append _ _ _).symm⟩

end Behavior

namespace Semantics

variable {L : Semantics Event Result}

/-! ### More on infinite executions -/

namespace Plus

/-- A nonempty sequence of silent transitions starts with a silent transition. -/
theorem nil_inv {s s' : L.State} (h : L.Plus s [] s') :
    ∃ s'', L.step s [] s'' ∧ L.Star s'' [] s' := by
  obtain ⟨hs, hst, ht⟩ := h
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp ht.symm
  exact ⟨_, hs, hst⟩

end Plus

namespace ForeverSilent

/-- Coinduction principle for `ForeverSilent` with nonempty sequences of silent
transitions. -/
theorem of_plus (P : L.State → Prop) (hP : ∀ x, P x → ∃ x', L.Plus x [] x' ∧ P x')
    {s : L.State} (hs : P s) : L.ForeverSilent s := by
  refine ⟨fun x => ∃ x', L.Star x [] x' ∧ P x', ⟨s, .refl s, hs⟩, ?_⟩
  rintro x ⟨x', hst, hx'⟩
  rcases hst.nil_step with rfl | ⟨y, hy, hst'⟩
  · obtain ⟨x'', hp, hx''⟩ := hP x hx'
    obtain ⟨y, hy, hst'⟩ := hp.nil_inv
    exact ⟨y, hy, x'', hst', hx''⟩
  · exact ⟨y, hy, x', hst', hx'⟩

end ForeverSilent

namespace ForeverReactive

/-- A reactive execution can be preceded by a finite sequence of transitions. -/
theorem star {s s' : L.State} {t : Trace Event} {T : TraceInf Event}
    (hst : L.Star s t s') (h : L.ForeverReactive s' T) : L.ForeverReactive s (t ++ω T) := by
  obtain ⟨P, hs', hP⟩ := h
  refine ⟨fun x U => (x = s ∧ U = t ++ω T) ∨ P x U, .inl ⟨rfl, rfl⟩, ?_⟩
  rintro x U (⟨rfl, rfl⟩ | hx)
  · obtain ⟨t', s'', T', hst', ht', rfl, hs''⟩ := hP s' T hs'
    refine ⟨t ++ t', s'', T', hst.trans hst', by simp [ht'], by simp, .inr hs''⟩
  · obtain ⟨t', x', U', hst', ht', rfl, hx'⟩ := hP x U hx
    exact ⟨t', x', U', hst', ht', rfl, .inr hx'⟩

end ForeverReactive

/-! ### Existence of behaviours -/

/-- Behaviours can be preceded by a finite sequence of transitions. -/
theorem StateBehaves.app {s₁ s₂ : L.State} {t : Trace Event} {b : Behavior Event Result}
    (hst : L.Star s₁ t s₂) (h : L.StateBehaves s₂ b) : L.StateBehaves s₁ (b.app t) := by
  cases h with
  | terminates h hf => exact .terminates (hst.trans h) hf
  | diverges h hf => exact .diverges (hst.trans h) hf
  | reacts h => exact .reacts (ForeverReactive.star hst h)
  | goesWrong h hn hf => exact .goesWrong (hst.trans h) hn hf

/-- If every state reachable from `s₀` can reach a state by a sequence of
transitions with nonempty trace, then `s₀` has a reactive execution.  The
infinite trace is built by choosing such a sequence for every state. -/
private theorem behaviors_reacts {s₀ : L.State}
    (H : ∀ s₁ t₁, L.Star s₀ t₁ s₁ → ∃ t₂ s₂, L.Star s₁ t₂ s₂ ∧ t₂ ≠ []) :
    ∃ T, L.ForeverReactive s₀ T := by
  let R x := ∃ t, L.Star s₀ t x
  have H' : ∀ x, ∃ (c : Trace Event) (x' : L.State), R x → L.Star x c x' ∧ c ≠ [] ∧ R x' := by
    intro x
    by_cases hx : R x
    · obtain ⟨t₁, hx⟩ := hx
      obtain ⟨t₂, x', hst, ht⟩ := H x t₁ hx
      exact ⟨t₂, x', fun _ => ⟨hst, ht, t₁ ++ t₂, hx.trans hst⟩⟩
    · exact ⟨[], x, fun h => absurd h hx⟩
  obtain ⟨chunk, H''⟩ := Classical.axiomOfChoice H'
  obtain ⟨next, hspec⟩ := Classical.axiomOfChoice H''
  -- Some event exists, as `s₀` emits a nonempty trace.
  obtain ⟨e₀, -⟩ := List.exists_mem_of_ne_nil _ (hspec s₀ ⟨[], .refl s₀⟩).2.1
  -- The stream emits the pending events of the current chunk, then the chunk
  -- of the next state.
  let out : Trace Event × L.State → Event := fun p =>
    match p.1 with
    | e :: _ => e
    | [] => (chunk p.2).headD e₀
  let nxt : Trace Event × L.State → Trace Event × L.State := fun p =>
    match p.1 with
    | _ :: l => (l, p.2)
    | [] => ((chunk p.2).tail, next p.2)
  let T x := TraceInf.corec out nxt ([], x)
  have hpending : ∀ l x, TraceInf.corec out nxt (l, x) = l ++ω T x := by
    intro l x
    induction l with
    | nil => simp [T]
    | cons e l ih =>
      rw [TraceInf.corec_eq, TraceInf.cons_append]
      exact congrArg (TraceInf.cons e) ih
  have hT : ∀ x, R x → T x = chunk x ++ω T (next x) := by
    intro x hx
    obtain ⟨-, hc, -⟩ := hspec x hx
    obtain ⟨e, l, hel⟩ := List.exists_cons_of_ne_nil hc
    show TraceInf.corec out nxt ([], x) = _
    rw [TraceInf.corec_eq]
    simp only [out, nxt, hel, List.headD_cons, List.tail_cons]
    rw [hpending, TraceInf.cons_append]
  refine ⟨T s₀, fun x U => R x ∧ U = T x, ⟨⟨[], .refl s₀⟩, rfl⟩, ?_⟩
  rintro x U ⟨hx, rfl⟩
  obtain ⟨hst, hc, hx'⟩ := hspec x hx
  exact ⟨chunk x, next x, T (next x), hst, hc, hT x hx, hx', rfl⟩

/-- Every state has a behaviour (classically). -/
theorem stateBehaves_exists (s₀ : L.State) : ∃ b, L.StateBehaves s₀ b := by
  by_cases H : ∀ s₁ t₁, L.Star s₀ t₁ s₁ → ∃ t₂ s₂, L.step s₁ t₂ s₂
  · by_cases H' : ∃ s₁ t₁, L.Star s₀ t₁ s₁ ∧
        ∀ s₂ t₂, L.Star s₁ t₂ s₂ → ∃ s₃, L.step s₂ [] s₃
    · -- Silent divergence: from some point on, silent transitions are always possible.
      obtain ⟨s₁, t₁, hst, hs₁⟩ := H'
      refine ⟨.diverges t₁, .diverges hst ⟨fun x => ∃ t, L.Star s₁ t x, ⟨[], .refl s₁⟩, ?_⟩⟩
      rintro x ⟨t, hx⟩
      obtain ⟨x', hx'⟩ := hs₁ x t hx
      exact ⟨x', hx', t ++ [], hx.right hx'⟩
    · -- Reactive divergence: events keep being emitted.
      replace H' : ∀ s₁ t₁, L.Star s₀ t₁ s₁ →
          ∃ s₂ t₂, L.Star s₁ t₂ s₂ ∧ ∀ s₃, ¬ L.step s₂ [] s₃ :=
        fun s₁ t₁ hst => Classical.byContradiction fun hne =>
          H' ⟨s₁, t₁, hst, fun s₂ t₂ hst₂ => Classical.byContradiction fun hn =>
            hne ⟨s₂, t₂, hst₂, fun s₃ hs₃ => hn ⟨s₃, hs₃⟩⟩⟩
      obtain ⟨T, hT⟩ := behaviors_reacts (L := L) (s₀ := s₀) fun s₁ t₁ hst => by
        obtain ⟨s₂, t₂, hst₂, hs₂⟩ := H' s₁ t₁ hst
        obtain ⟨t₃, s₃, hs₃⟩ := H s₂ (t₁ ++ t₂) (hst.trans hst₂)
        refine ⟨t₂ ++ t₃, s₃, hst₂.right hs₃, fun h => ?_⟩
        obtain ⟨-, rfl⟩ := List.append_eq_nil_iff.mp h
        exact hs₂ s₃ hs₃
      exact ⟨.reacts T, .reacts hT⟩
  · -- A stuck state is reachable: termination or going wrong.
    obtain ⟨s₁, t₁, hst, hs₁⟩ : ∃ s₁ t₁, L.Star s₀ t₁ s₁ ∧ L.Nostep s₁ :=
      Classical.byContradiction fun hne => H fun s₁ t₁ hst =>
        Classical.byContradiction fun hn => hne ⟨s₁, t₁, hst, fun t₂ s₂ h => hn ⟨t₂, s₂, h⟩⟩
    by_cases hf : ∃ r, L.final s₁ r
    · obtain ⟨r, hr⟩ := hf
      exact ⟨.terminates t₁ r, .terminates hst hr⟩
    · exact ⟨.goesWrong t₁, .goesWrong hst hs₁ fun r hr => hf ⟨r, hr⟩⟩

/-- Every program has a behaviour (classically). -/
theorem programBehaves_exists (L : Semantics Event Result) : ∃ b, L.ProgramBehaves b := by
  by_cases h : ∃ s, L.initial s
  · obtain ⟨s, hs⟩ := h
    obtain ⟨b, hb⟩ := stateBehaves_exists s
    exact ⟨b, .runs hs hb⟩
  · exact ⟨.goesWrong [], .initiallyWrong fun s hs => h ⟨s, hs⟩⟩

end Semantics

/-! ### Forward simulations and behaviours -/

namespace FSim

variable {L₁ L₂ : Semantics Event Result} (S : FSim L₁ L₂)
include S

/-- Silent divergence is preserved by forward simulations: by well-founded
induction on the index, the target eventually makes a transition. -/
theorem forever_silent {i : S.Index} {s₁ : L₁.State} {s₂ : L₂.State}
    (hm : S.Match i s₁ s₂) (h : L₁.ForeverSilent s₁) : L₂.ForeverSilent s₂ := by
  have key : ∀ i x y, S.Match i x y → L₁.ForeverSilent x →
      ∃ y', L₂.Plus y [] y' ∧ ∃ i' x', S.Match i' x' y' ∧ L₁.ForeverSilent x' := by
    intro i
    induction i using S.wf.induction with
    | _ i ih =>
      intro x y hm hx
      obtain ⟨x', hst, hx'⟩ := hx.unfold
      obtain ⟨i', y', hst₂ | ⟨hst₂, hi⟩, hm'⟩ := S.simulation _ _ _ hst i y hm
      · exact ⟨y', hst₂, i', x', hm', hx'⟩
      · rcases hst₂.inv with ⟨rfl, -⟩ | hp
        · exact ih i' hi x' y hm' hx'
        · exact ⟨y', hp, i', x', hm', hx'⟩
  exact Semantics.ForeverSilent.of_plus
    (fun y => ∃ i x, S.Match i x y ∧ L₁.ForeverSilent x)
    (fun y ⟨i, x, hm, hx⟩ => key i x y hm hx) ⟨i, s₁, hm, h⟩

/-- Reactive divergence is preserved by forward simulations. -/
theorem forever_reactive {i : S.Index} {s₁ : L₁.State} {s₂ : L₂.State} {T : TraceInf Event}
    (hm : S.Match i s₁ s₂) (h : L₁.ForeverReactive s₁ T) : L₂.ForeverReactive s₂ T := by
  refine ⟨fun y U => ∃ i x, S.Match i x y ∧ L₁.ForeverReactive x U, ⟨i, s₁, hm, h⟩, ?_⟩
  rintro y U ⟨i, x, hm, hx⟩
  obtain ⟨t, x', U', hst, ht, rfl, hx'⟩ := hx.unfold
  obtain ⟨i', y', hst₂, hm'⟩ := S.simulation_star hst hm
  exact ⟨t, y', U', hst₂, ht, rfl, i', x', hm', hx'⟩

/-- Every behaviour of a state of `L₁` is improved by a behaviour of a matching
state of `L₂`. -/
theorem stateBehaves {i : S.Index} {s₁ : L₁.State} {s₂ : L₂.State}
    {b₁ : Behavior Event Result} (hm : S.Match i s₁ s₂) (h : L₁.StateBehaves s₁ b₁) :
    ∃ b₂, L₂.StateBehaves s₂ b₂ ∧ b₁.Improves b₂ := by
  cases h with
  | terminates hst hf =>
    obtain ⟨i', s₂', hst₂, hm'⟩ := S.simulation_star hst hm
    exact ⟨_, .terminates hst₂ (S.final _ _ _ _ hm' hf), .refl _⟩
  | diverges hst hf =>
    obtain ⟨i', s₂', hst₂, hm'⟩ := S.simulation_star hst hm
    exact ⟨_, .diverges hst₂ (S.forever_silent hm' hf), .refl _⟩
  | reacts hr => exact ⟨_, .reacts (S.forever_reactive hm hr), .refl _⟩
  | @goesWrong t _ hst _ _ =>
    -- `L₂` continues with an arbitrary behaviour after the trace `t`.
    obtain ⟨i', s₂', hst₂, -⟩ := S.simulation_star hst hm
    obtain ⟨b, hb⟩ := Semantics.stateBehaves_exists s₂'
    exact ⟨b.app t, .app hst₂ hb, .inr ⟨t, rfl, b, rfl⟩⟩

/-- Forward simulations preserve behaviours: every behaviour of `L₁` is improved
by a behaviour of `L₂`. -/
theorem behavior_improves {b₁ : Behavior Event Result} (h : L₁.ProgramBehaves b₁) :
    ∃ b₂, L₂.ProgramBehaves b₂ ∧ b₁.Improves b₂ := by
  cases h with
  | runs hs hb =>
    obtain ⟨i, s₂, hs₂, hm⟩ := S.initial _ hs
    obtain ⟨b₂, hb₂, himp⟩ := S.stateBehaves hm hb
    exact ⟨b₂, .runs hs₂ hb₂, himp⟩
  | initiallyWrong _ =>
    obtain ⟨b₂, hb₂⟩ := Semantics.programBehaves_exists L₂
    exact ⟨b₂, hb₂, .goesWrong_nil _⟩

/-- Forward simulations preserve behaviours that do not go wrong. -/
theorem same_safe_behavior {b : Behavior Event Result} (h : L₁.ProgramBehaves b)
    (hb : b.NotWrong) : L₂.ProgramBehaves b := by
  obtain ⟨b₂, hb₂, rfl | ⟨t, rfl, -⟩⟩ := S.behavior_improves h
  · exact hb₂
  · exact hb.elim

end FSim

theorem ForwardSimulation.behavior_improves {L₁ L₂ : Semantics Event Result}
    (h : ForwardSimulation L₁ L₂) {b₁ : Behavior Event Result} (hb : L₁.ProgramBehaves b₁) :
    ∃ b₂, L₂.ProgramBehaves b₂ ∧ b₁.Improves b₂ :=
  let ⟨S⟩ := h
  S.behavior_improves hb

theorem ForwardSimulation.same_safe_behavior {L₁ L₂ : Semantics Event Result}
    (h : ForwardSimulation L₁ L₂) {b : Behavior Event Result} (hb : L₁.ProgramBehaves b)
    (hw : b.NotWrong) : L₂.ProgramBehaves b :=
  let ⟨S⟩ := h
  S.same_safe_behavior hb hw

/-! ### Backward simulations and behaviours -/

namespace Semantics

variable {L : Semantics Event Result}

/-- `s` is safe along the behaviour `b`: every state reachable from `s` by a
prefix of `b` is final or can make a transition. -/
def SafeAlong (L : Semantics Event Result) (s : L.State) (b : Behavior Event Result) : Prop :=
  ∀ (t : Trace Event) (s' : L.State) (b' : Behavior Event Result), L.Star s t s' →
    b = b'.app t → (∃ r, L.final s' r) ∨ ∃ t' s'', L.step s' t' s''

namespace SafeAlong

theorem safe {s : L.State} {b : Behavior Event Result} (h : L.SafeAlong s b) : L.Safe s :=
  fun s' hst => h [] s' b hst (Behavior.app_nil b).symm

theorem star {s s' : L.State} {t : Trace Event} {b : Behavior Event Result}
    (h : L.SafeAlong s (b.app t)) (hst : L.Star s t s') : L.SafeAlong s' b :=
  fun t' s'' b' hst' hb => h (t ++ t') s'' b' (hst.trans hst') (by rw [hb, Behavior.app_append])

/-- If `s` is not safe along `b`, it goes wrong after a prefix of `b`. -/
theorem goesWrong_of_not {s : L.State} {b : Behavior Event Result} (h : ¬ L.SafeAlong s b) :
    ∃ t, Behavior.Prefix t b ∧ L.StateBehaves s (.goesWrong t) := by
  simp only [SafeAlong, Classical.not_forall, not_or, not_exists] at h
  obtain ⟨t, s', b', hst, hb, hf, hn⟩ := h
  exact ⟨t, ⟨b', hb⟩, .goesWrong hst hn hf⟩

end SafeAlong

end Semantics

namespace BSim

variable {L₁ L₂ : Semantics Event Result} (S : BSim L₁ L₂)
include S

/-- A sequence of transitions of `L₂` is matched by a sequence of transitions of
`L₁`, provided `L₁` is safe along the trace. -/
theorem simulation_star_safeAlong {s₂ s₂' : L₂.State} {t : Trace Event}
    (h : L₂.Star s₂ t s₂') {i : S.Index} {s₁ : L₁.State} {b : Behavior Event Result}
    (hm : S.Match i s₁ s₂) (hs : L₁.SafeAlong s₁ (b.app t)) :
    ∃ i' s₁', L₁.Star s₁ t s₁' ∧ S.Match i' s₁' s₂' := by
  induction h generalizing i s₁ with
  | refl => exact ⟨i, s₁, .refl s₁, hm⟩
  | @step _ _ _ t₁ t₂ _ hst _ ht ih =>
    subst ht
    obtain ⟨i', s₁', hst₁, hm'⟩ := S.simulation _ _ _ hst i s₁ hm hs.safe
    have hst₁ : L₁.Star s₁ t₁ s₁' := by
      rcases hst₁ with hp | ⟨hs, -⟩
      · exact hp.star
      · exact hs
    rw [Behavior.app_append] at hs
    obtain ⟨i'', s₁'', hst₁', hm''⟩ := ih hm' (hs.star hst₁)
    exact ⟨i'', s₁'', hst₁.trans hst₁', hm''⟩

/-- Silent divergence of `L₂` is matched by silent divergence of safe states of
`L₁`: by well-founded induction on the index, `L₁` eventually makes a
transition. -/
theorem forever_silent {i : S.Index} {s₁ : L₁.State} {s₂ : L₂.State}
    (hm : S.Match i s₁ s₂) (h : L₂.ForeverSilent s₂) (hs : L₁.Safe s₁) :
    L₁.ForeverSilent s₁ := by
  have key : ∀ i x y, S.Match i x y → L₂.ForeverSilent y → L₁.Safe x →
      ∃ x', L₁.Plus x [] x' ∧ ∃ i' y', S.Match i' x' y' ∧ L₂.ForeverSilent y' ∧ L₁.Safe x' := by
    intro i
    induction i using S.wf.induction with
    | _ i ih =>
      intro x y hm hy hx
      obtain ⟨y', hst, hy'⟩ := hy.unfold
      obtain ⟨i', x', hst₁ | ⟨hst₁, hi⟩, hm'⟩ := S.simulation _ _ _ hst i x hm hx
      · exact ⟨x', hst₁, i', y', hm', hy', hx.star hst₁.star⟩
      · rcases hst₁.inv with ⟨rfl, -⟩ | hp
        · exact ih i' hi x y' hm' hy' hx
        · exact ⟨x', hp, i', y', hm', hy', hx.star hst₁⟩
  exact Semantics.ForeverSilent.of_plus
    (fun x => ∃ i y, S.Match i x y ∧ L₂.ForeverSilent y ∧ L₁.Safe x)
    (fun x ⟨i, y, hm, hy, hx⟩ => key i x y hm hy hx) ⟨i, s₂, hm, h, hs⟩

/-- Reactive divergence of `L₂` is matched by `L₁`, provided `L₁` is safe along
it. -/
theorem forever_reactive {i : S.Index} {s₁ : L₁.State} {s₂ : L₂.State} {T : TraceInf Event}
    (hm : S.Match i s₁ s₂) (h : L₂.ForeverReactive s₂ T)
    (hs : L₁.SafeAlong s₁ (.reacts T)) : L₁.ForeverReactive s₁ T := by
  refine ⟨fun x U => ∃ i y, S.Match i x y ∧ L₂.ForeverReactive y U ∧
    L₁.SafeAlong x (.reacts U), ⟨i, s₂, hm, h, hs⟩, ?_⟩
  rintro x U ⟨i, y, hm, hy, hx⟩
  obtain ⟨t, y', U', hst, ht, rfl, hy'⟩ := hy.unfold
  -- `reacts (t ++ω U')` is `reacts U'` preceded by `t`.
  have hx : L₁.SafeAlong x ((Behavior.reacts U').app t) := hx
  obtain ⟨i', x', hst₁, hm'⟩ := S.simulation_star_safeAlong hst hm hx
  exact ⟨t, x', U', hst₁, ht, rfl, i', y', hm', hy', hx.star hst₁⟩

/-- Every behaviour of a state of `L₂` improves on a behaviour of a matching
state of `L₁`. -/
theorem stateBehaves {i : S.Index} {s₁ : L₁.State} {s₂ : L₂.State}
    {b₂ : Behavior Event Result} (hm : S.Match i s₁ s₂) (h : L₂.StateBehaves s₂ b₂) :
    ∃ b₁, L₁.StateBehaves s₁ b₁ ∧ b₁.Improves b₂ := by
  by_cases hs : L₁.SafeAlong s₁ b₂
  · -- `L₁` does not go wrong along `b₂`, so it has the same behaviour.
    refine ⟨b₂, ?_, .refl _⟩
    cases h with
    | @terminates t _ r hst hf =>
      have hs : L₁.SafeAlong s₁ ((Behavior.terminates [] r).app t) := by
        simpa [Behavior.app] using hs
      obtain ⟨i', s₁', hst₁, hm'⟩ := S.simulation_star_safeAlong hst hm hs
      obtain ⟨s₁'', hst₁', hf₁⟩ := S.final _ _ _ _ hm' (hs.star hst₁).safe hf
      exact .terminates (by simpa using hst₁.trans hst₁') hf₁
    | @diverges t _ hst hf =>
      have hs : L₁.SafeAlong s₁ ((Behavior.diverges []).app t) := by
        simpa [Behavior.app] using hs
      obtain ⟨i', s₁', hst₁, hm'⟩ := S.simulation_star_safeAlong hst hm hs
      exact .diverges hst₁ (S.forever_silent hm' hf (hs.star hst₁).safe)
    | reacts hr => exact .reacts (S.forever_reactive hm hr hs)
    | @goesWrong t _ hst hn hf =>
      -- Impossible: `L₂` would make progress from a state matching a safe one.
      have hs : L₁.SafeAlong s₁ ((Behavior.goesWrong []).app t) := by
        simpa [Behavior.app] using hs
      obtain ⟨i', s₁', hst₁, hm'⟩ := S.simulation_star_safeAlong hst hm hs
      rcases S.progress _ _ _ hm' (hs.star hst₁).safe with ⟨r, hr⟩ | ⟨t', s₂'', hst₂⟩
      · exact (hf r hr).elim
      · exact (hn t' s₂'' hst₂).elim
  · -- `L₁` goes wrong after a prefix of `b₂`.
    obtain ⟨t, hp, hb⟩ := Semantics.SafeAlong.goesWrong_of_not hs
    exact ⟨_, hb, .inr ⟨t, rfl, hp⟩⟩

/-- Backward simulations preserve behaviours: every behaviour of `L₂` improves on
a behaviour of `L₁`.  This is the central property of compiler correctness. -/
theorem behavior_improves {b₂ : Behavior Event Result} (h : L₂.ProgramBehaves b₂) :
    ∃ b₁, L₁.ProgramBehaves b₁ ∧ b₁.Improves b₂ := by
  cases h with
  | @runs s₂ _ hs₂ hb =>
    by_cases h₁ : ∃ s₁, L₁.initial s₁
    · obtain ⟨s₁, hs₁⟩ := h₁
      obtain ⟨i, s₁', hs₁', hm⟩ := S.initial s₁ s₂ hs₁ hs₂
      obtain ⟨b₁, hb₁, himp⟩ := S.stateBehaves hm hb
      exact ⟨b₁, .runs hs₁' hb₁, himp⟩
    · exact ⟨_, .initiallyWrong fun s₁ hs₁ => h₁ ⟨s₁, hs₁⟩, .goesWrong_nil _⟩
  | initiallyWrong h₂ =>
    refine ⟨_, .initiallyWrong fun s₁ hs₁ => ?_, .refl _⟩
    obtain ⟨s₂, hs₂⟩ := S.initialExists s₁ hs₁
    exact h₂ s₂ hs₂

/-- If `L₁` does not go wrong, every behaviour of `L₂` is a behaviour of `L₁`. -/
theorem same_safe_behavior (h₁ : ∀ b, L₁.ProgramBehaves b → b.NotWrong)
    {b : Behavior Event Result} (h : L₂.ProgramBehaves b) : L₁.ProgramBehaves b := by
  obtain ⟨b₁, hb₁, rfl | ⟨t, rfl, -⟩⟩ := S.behavior_improves h
  · exact hb₁
  · exact (h₁ _ hb₁).elim

end BSim

theorem BackwardSimulation.behavior_improves {L₁ L₂ : Semantics Event Result}
    (h : BackwardSimulation L₁ L₂) {b₂ : Behavior Event Result} (hb : L₂.ProgramBehaves b₂) :
    ∃ b₁, L₁.ProgramBehaves b₁ ∧ b₁.Improves b₂ :=
  let ⟨S⟩ := h
  S.behavior_improves hb

theorem BackwardSimulation.same_safe_behavior {L₁ L₂ : Semantics Event Result}
    (h : BackwardSimulation L₁ L₂) (h₁ : ∀ b, L₁.ProgramBehaves b → b.NotWrong)
    {b : Behavior Event Result} (hb : L₂.ProgramBehaves b) : L₁.ProgramBehaves b :=
  let ⟨S⟩ := h
  S.same_safe_behavior h₁ hb

end Behaviors

/-! ## Compilers

A compiler (or a single compiler pass) maps programs of a source language to
programs of a target language, possibly failing.  It is correct if there is a
backward simulation between the semantics of every source program and that of
its compiled version; correctness then gives preservation of behaviours, and
correct passes compose. -/

/-- A language: a type of programs, each of which has a semantics. -/
structure Language (Event Result : Type) where
  Program : Type
  sem : Program → Semantics Event Result

/-- A compiler from `S` to `T`: a partial function on programs. -/
def Compiler (S T : Language Event Result) : Type :=
  S.Program → Option T.Program

namespace Compiler

variable {S T U : Language Event Result}

/-- The identity compiler. -/
def id (S : Language Event Result) : Compiler S S :=
  some

/-- Run `c₁`, then `c₂`. -/
def comp (c₁ : Compiler S T) (c₂ : Compiler T U) : Compiler S U :=
  fun p => (c₁ p).bind c₂

/-- Correctness, the property one ultimately wants: there is a backward
simulation from every source program to its compiled version. -/
def Correct (c : Compiler S T) : Prop :=
  ∀ p tp, c p = some tp → BackwardSimulation (S.sem p) (T.sem tp)

/-- Forward correctness, the property that is usually easier to prove for a
single pass: there is a forward simulation from every source program to its
compiled version. -/
def ForwardCorrect (c : Compiler S T) : Prop :=
  ∀ p tp, c p = some tp → ForwardSimulation (S.sem p) (T.sem tp)

theorem forwardCorrect_id (S : Language Event Result) : (id S).ForwardCorrect := by
  rintro p _ ⟨⟩
  exact ⟨FSim.ofStep Eq (fun s h => ⟨s, h, rfl⟩) (fun _ _ _ h hf => h ▸ hf)
    (fun _ _ s₁' h _ hm => ⟨s₁', hm ▸ h, rfl⟩)⟩

theorem comp_eq_some {c₁ : Compiler S T} {c₂ : Compiler T U} {p : S.Program}
    {up : U.Program} (h : c₁.comp c₂ p = some up) :
    ∃ tp, c₁ p = some tp ∧ c₂ tp = some up :=
  Option.bind_eq_some_iff.mp h

/-- Forward-correct compilers compose. -/
theorem ForwardCorrect.comp {c₁ : Compiler S T} {c₂ : Compiler T U}
    (h₁ : c₁.ForwardCorrect) (h₂ : c₂.ForwardCorrect) : (c₁.comp c₂).ForwardCorrect := by
  intro p up h
  obtain ⟨tp, hp, htp⟩ := comp_eq_some h
  exact (h₁ p tp hp).trans (h₂ tp up htp)

/-- Correct compilers compose, provided target programs emit at most one event
per transition. -/
theorem Correct.comp {c₁ : Compiler S T} {c₂ : Compiler T U}
    (hU : ∀ up, (U.sem up).SingleEvents) (h₁ : c₁.Correct) (h₂ : c₂.Correct) :
    (c₁.comp c₂).Correct := by
  intro p up h
  obtain ⟨tp, hp, htp⟩ := comp_eq_some h
  exact (h₁ p tp hp).trans (hU up) (h₂ tp up htp)

/-- A forward-correct compiler from a receptive source language to a
determinate target language is correct. -/
theorem ForwardCorrect.correct {ME : Event → Event → Prop} {c : Compiler S T}
    (hS : ∀ p, (S.sem p).Receptive ME) (hT : ∀ tp, (T.sem tp).Determinate ME)
    (h : c.ForwardCorrect) : c.Correct :=
  fun p tp hc => (h p tp hc).toBackward (hS p) (hT tp)

/-- Semantic preservation: every behaviour of a compiled program improves on a
behaviour of the source program. -/
theorem Correct.preservation {c : Compiler S T} (h : c.Correct) {p : S.Program}
    {tp : T.Program} (hc : c p = some tp) {b : Behavior Event Result}
    (hb : (T.sem tp).ProgramBehaves b) :
    ∃ b', (S.sem p).ProgramBehaves b' ∧ b'.Improves b :=
  (h p tp hc).behavior_improves hb

/-- If the source program cannot go wrong, every behaviour of the compiled
program is a behaviour of the source program. -/
theorem Correct.refinement {c : Compiler S T} (h : c.Correct) {p : S.Program}
    {tp : T.Program} (hc : c p = some tp)
    (hsafe : ∀ b, (S.sem p).ProgramBehaves b → b.NotWrong)
    {b : Behavior Event Result} (hb : (T.sem tp).ProgramBehaves b) :
    (S.sem p).ProgramBehaves b :=
  (h p tp hc).same_safe_behavior hsafe hb

end Compiler

end Smallstep

end
