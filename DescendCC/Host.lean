module

public import DescendCC.ScheduleIndependence

/-!
# Host programs

A minimal host language: kernel launches and outputs, which are the only
observable events.  It is given two semantics in the `Smallstep` framework.

* `hostSrc`: a launch is a single step, given by the sequential `KernelSeq`.
  If the kernel races, deadlocks, gets stuck or diverges there is no step, and
  the program goes wrong.
* `hostTgt`: a launch starts the threads, which then interleave in silent
  `PStep`s; the host continues when all of them are done.

`host_backward` is the parallel layer of the compiler theorem.
-/

@[expose] public section

namespace SPMD

open Smallstep

variable {Loc Val : Type} [DecidableEq Loc] (L : ThreadLang Loc Val)

/-- A host program: kernel launches and outputs. -/
inductive Cmd where
  | launch (bs : List (List L.Local))
  | output (l : Loc)

/-- Source: a launch is a single step, given by the sequential semantics. -/
inductive SrcStep : Mem Loc Val × List (Cmd L) → Trace Val → Mem Loc Val × List (Cmd L) → Prop
  | launch {m m' bs p} : KernelSeq L bs m m' → SrcStep (m, .launch bs :: p) [] (m', p)
  | output {m l p} : SrcStep (m, .output l :: p) [m l] (m, p)

def hostSrc (m₀ : Mem Loc Val) (p : List (Cmd L)) : Semantics Val Unit where
  State := Mem Loc Val × List (Cmd L)
  step := SrcStep L
  initial s := s = (m₀, p)
  final s _ := s.2 = []

/-- Target: a launch starts the threads, which then interleave in silent steps;
the host continues when all of them are done. -/
inductive TgtStep :
    Mem Loc Val × List (Cmd L) × Option (List (List L.Local)) → Trace Val →
    Mem Loc Val × List (Cmd L) × Option (List (List L.Local)) → Prop
  | launch {m bs p} : TgtStep (m, .launch bs :: p, none) [] (m, p, some bs)
  | device {m bs m' bs' p} : PStep L ⟨m, bs⟩ ⟨m', bs'⟩ →
      TgtStep (m, p, some bs) [] (m', p, some bs')
  | join {m bs p} : PFinal L ⟨m, bs⟩ → TgtStep (m, p, some bs) [] (m, p, none)
  | output {m l p} : TgtStep (m, .output l :: p, none) [m l] (m, p, none)

def hostTgt (m₀ : Mem Loc Val) (p : List (Cmd L)) : Semantics Val Unit where
  State := Mem Loc Val × List (Cmd L) × Option (List (List L.Local))
  step := TgtStep L
  initial s := s = (m₀, p, none)
  final s _ := s.2.1 = [] ∧ s.2.2 = none

/-- How source and target states correspond in `host_backward`.  Outside a
kernel they are equal.  During a kernel the source has already taken its launch
step, to memory `m'`; the target is somewhere in an interleaving of that launch,
and the index `i` exceeds the number of device steps that can still follow, so
that it can decrease at every device step and at the final `join`. -/
inductive HMatch : Nat → Mem Loc Val × List (Cmd L) →
    Mem Loc Val × List (Cmd L) × Option (List (List L.Local)) → Prop
  | host {i m p} : HMatch i (m, p) (m, p, none)
  | device {i m' p m₀ bs₀ m bs} : KernelSeq L bs₀ m₀ m' →
      ReflTransGen (PStep L) ⟨m₀, bs₀⟩ ⟨m, bs⟩ →
      (∀ n s, StepsN (PStep L) n ⟨m, bs⟩ s → n + 1 ≤ i) →
      HMatch i (m', p) (m, p, some bs)

/-- The parallel layer as a backward simulation, built from
`schedule_independence`.  The source takes its launch step when the target
launches; a safe source guarantees that the sequential run exists.  The target's
device steps and its `join` are then matched by no source step, with a
decreasing index. -/
theorem host_backward (hL : L.WellBehaved) (m₀ : Mem Loc Val) (p : List (Cmd L)) :
    BackwardSimulation (hostSrc L m₀ p) (hostTgt L m₀ p) := by
  refine ⟨{
    Index := Nat
    order := (· < ·)
    wf := Nat.lt_wfRel.wf
    Match := HMatch L
    initialExists := fun _ _ => ⟨(m₀, p, none), rfl⟩
    initial := ?_
    final := ?_
    progress := ?_
    simulation := ?_ }⟩
  · rintro s₁ s₂ (rfl : s₁ = _) (rfl : s₂ = _)
    exact ⟨0, (m₀, p), rfl, .host⟩
  · intro i s₁ s₂ r hm _ hf
    cases hm with
    | host => exact ⟨_, .refl _, hf.1⟩
    | device => exact absurd hf.2 (by simp)
  · intro i s₁ s₂ hm _
    cases hm with
    | @host m p' =>
      cases p' with
      | nil => exact .inl ⟨(), rfl, rfl⟩
      | cons c p'' =>
        cases c with
        | launch bs => exact .inr ⟨[], _, TgtStep.launch⟩
        | output l => exact .inr ⟨_, _, TgtStep.output⟩
    | device hk hr _ =>
      rcases (schedule_independence hL hk).2.1 _ hr with hf | ⟨⟨m'', bs''⟩, hs'⟩
      · exact .inr ⟨[], _, TgtStep.join hf⟩
      · exact .inr ⟨[], _, TgtStep.device hs'⟩
  · intro s₂ t s₂' hst i s₁ hm hs
    cases hst with
    | @launch m bs p' =>
      cases hm with
      | host =>
        obtain ⟨m', hk⟩ : ∃ m', KernelSeq L bs m m' := by
          rcases hs _ (.refl _) with ⟨r, hr⟩ | ⟨t, s'', hst'⟩
          · exact absurd hr (by simp [hostSrc])
          · cases hst' with
            | launch hk => exact ⟨_, hk⟩
        obtain ⟨⟨N, hN⟩, -, -⟩ := schedule_independence hL hk
        exact ⟨N + 1, (m', p'), .inl (.one (SrcStep.launch hk)),
          .device hk .refl fun n s h => Nat.succ_le_succ (hN n s h)⟩
    | @device m bs m' bs' p' hp =>
      cases hm with
      | device hk hr hb =>
        refine ⟨i - 1, _, .inr ⟨.refl _, ?_⟩, .device hk (.tail hr hp) ?_⟩
        · have := hb 1 _ (.succ hp .zero)
          show i - 1 < i
          omega
        · intro n s hn
          have := hb (n + 1) s (.succ hp hn)
          omega
    | @join m bs p' hf =>
      cases hm with
      | device hk hr hb =>
        have hmem : m = _ := (schedule_independence hL hk).2.2 _ hr hf
        subst hmem
        refine ⟨0, _, .inr ⟨.refl _, ?_⟩, .host⟩
        have := hb 0 _ .zero
        show 0 < i
        omega
    | @output m l p' =>
      cases hm with
      | host => exact ⟨i, _, .inl (.one SrcStep.output), .host⟩

theorem hostSrc_receptive (m₀ : Mem Loc Val) (p : List (Cmd L)) :
    (hostSrc L m₀ p).Receptive Eq where
  receptive := by
    intro s t₁ s₁ t₂ h hm
    have : t₁ = t₂ := by
      clear h
      induction hm with
      | nil => rfl
      | cons he _ ih => rw [he, ih]
    exact ⟨s₁, this ▸ h⟩
  singleEvents := by
    intro s t s' h
    cases h <;> simp

theorem hostTgt_singleEvents (m₀ : Mem Loc Val) (p : List (Cmd L)) :
    (hostTgt L m₀ p).SingleEvents := by
  intro s t s' h
  cases h <;> simp

/-- The sequential host semantics is determinate if threads are well behaved:
a launch has at most one result (`KernelSeq.det`). -/
theorem hostSrc_determinate (hL : L.WellBehaved) (m₀ : Mem Loc Val) (p : List (Cmd L)) :
    (hostSrc L m₀ p).Determinate Eq where
  determ := by
    intro s t₁ s₁ t₂ s₂ h₁ h₂
    cases h₁ with
    | launch hk₁ =>
      cases h₂ with
      | launch hk₂ => exact ⟨.nil, fun _ => by rw [KernelSeq.det hL hk₁ hk₂]⟩
    | output =>
      cases h₂ with
      | output => exact ⟨.cons rfl .nil, fun _ => rfl⟩
  singleEvents := (hostSrc_receptive L m₀ p).singleEvents
  initialDeterm := by
    intro s₁ s₂ h₁ h₂
    exact h₁.trans h₂.symm
  finalNostep := by
    rintro ⟨m, p'⟩ r (hf : p' = []) t s' hst
    subst hf
    cases hst
  finalDeterm := by
    intro _ _ _ _ _
    rfl

end SPMD

end
