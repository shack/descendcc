module

public import DescendCC.Determinism

/-!
# Schedule independence

Proof of `schedule_independence`: if the sequential run of a kernel is defined,
every interleaving terminates, none gets stuck, and every complete one ends
with the memory of the sequential run.

The invariant is that from every reachable parallel state, the *sequential*
semantics started in that state still succeeds without races and reaches the
same final memory.  It is preserved by both kinds of parallel step.

* A thread step can be moved to the front of the sequential run
  (`GridRunN.rotate`).  Everything the sequential run does before that step
  comes from other blocks, or from other threads of the same block between the
  same barriers.  Race freedom makes all of it independent of the step
  (`Indep`): such accesses commute, and the moved step reads the same value it
  read in the sequential run.  The sequential run loses one log entry.
* A barrier step lets a block that is waiting enter its next epoch
  (`GridRunN.barrier`).  The sequential run loses one barrier.

Since every parallel step shortens the sequential run, interleavings
terminate.  The sequential run also tells which parallel step is possible next
(`GridRunN.progress`), and once all threads are done it changes nothing
(`GridRunN.final`).

To count barriers, and to let blocks start in different epochs, the proof uses
the variants `BlockRunN` and `GridRunN` of `BlockRun` and `GridRun`.
-/

@[expose] public section

namespace SPMD

open Smallstep

variable {Loc Val : Type}

/-! ## Independent accesses -/

/-- `a` and `x` do not touch a common location, unless both only read it. -/
def Indep (a x : Access Loc Val) : Prop :=
  ∀ l, a.loc? = some l → x.loc? = some l → a.isWrite = false ∧ x.isWrite = false

theorem Access.SameShape.loc_isWrite {a a₁ : Access Loc Val} (h : a.SameShape a₁) :
    a.loc? = a₁.loc? ∧ a.isWrite = a₁.isWrite := by
  cases a <;> cases a₁ <;> simp_all [Access.SameShape, Access.loc?, Access.isWrite]

theorem Indep.of_sameShape {a a₁ x : Access Loc Val} (h : a.SameShape a₁) (hi : Indep a₁ x) :
    Indep a x := by
  obtain ⟨hl, hw⟩ := h.loc_isWrite
  intro l h₁ h₂
  rw [hl] at h₁
  rw [hw]
  exact hi l h₁ h₂

/-- Entries of threads that run concurrently: threads of different blocks, or
different threads of one block between the same barriers. -/
def Concurrent (e₁ e₂ : Entry Loc Val) : Prop :=
  e₁.blk ≠ e₂.blk ∨ (e₁.thr ≠ e₂.thr ∧ e₁.epoch = e₂.epoch)

theorem indep_of_raceFree {log : List (Entry Loc Val)} (h : RaceFree log) {e₁ e₂ : Entry Loc Val}
    (h₁ : e₁ ∈ log) (h₂ : e₂ ∈ log) (hc : Concurrent e₁ e₂) : Indep e₁.acc e₂.acc := by
  intro l hl₁ hl₂
  have hnw : ¬ (e₁.acc.isWrite = true ∨ e₂.acc.isWrite = true) := fun hw =>
    h e₁ h₁ e₂ h₂ ⟨hc, ⟨l, hl₁, hl₂⟩, hw⟩
  constructor
  · cases hw : e₁.acc.isWrite
    · rfl
    · exact absurd (.inl hw) hnw
  · cases hw : e₂.acc.isWrite
    · rfl
    · exact absurd (.inr hw) hnw

variable [DecidableEq Loc]

namespace Indep

variable {a x : Access Loc Val} (h : Indep a x)
include h

theorem allowed_apply (M : Mem Loc Val) :
    Access.Allowed (Access.apply M a) x ↔ Access.Allowed M x := by
  cases x with
  | nop => exact Iff.rfl
  | write => exact Iff.rfl
  | read l v =>
    cases a with
    | nop => exact Iff.rfl
    | read => exact Iff.rfl
    | write l' w =>
      have hne : l ≠ l' := by
        rintro rfl
        exact absurd (h l rfl rfl).1 (by simp [Access.isWrite])
      simp [Access.Allowed, Access.apply, Mem.update, hne]

theorem apply_comm (M : Mem Loc Val) :
    Access.apply (Access.apply M a) x = Access.apply (Access.apply M x) a := by
  cases a with
  | nop => rfl
  | read => rfl
  | write l w =>
    cases x with
    | nop => rfl
    | read => rfl
    | write l' w' =>
      have hne : l ≠ l' := by
        rintro rfl
        exact absurd (h l rfl rfl).1 (by simp [Access.isWrite])
      funext l''
      simp only [Access.apply, Mem.update]
      by_cases h₁ : l'' = l' <;> by_cases h₂ : l'' = l <;> simp_all

theorem allowed_of (M : Mem Loc Val) (ha : Access.Allowed M a) :
    Access.Allowed (Access.apply M x) a := by
  cases a with
  | nop => trivial
  | write => trivial
  | read l v =>
    cases x with
    | nop => exact ha
    | read => exact ha
    | write l' w =>
      have hne : l ≠ l' := by
        rintro rfl
        exact absurd (h l rfl rfl).2 (by simp [Access.isWrite])
      simpa [Access.Allowed, Access.apply, Mem.update, hne] using ha

end Indep

/-! ## Counting barriers -/

variable (L : ThreadLang Loc Val)

/-- `BlockRun`, counting the barriers passed. -/
inductive BlockRunN (b : Nat) :
    Nat → Nat → Mem Loc Val → List L.Local → List (Entry Loc Val) → Mem Loc Val → Prop
  | finish {k m cs log m' cs'} : Phase L b k 0 m cs log m' cs' → (∀ c ∈ cs', L.done c) →
      BlockRunN b 0 k m cs log m'
  | sync {n k m cs log₁ m₁ cs' cs'' log₂ m₂} : Phase L b k 0 m cs log₁ m₁ cs' →
      Smallstep.Forall₂ L.barrier cs' cs'' → BlockRunN b n (k + 1) m₁ cs'' log₂ m₂ →
      BlockRunN b (n + 1) k m cs (log₁ ++ log₂) m₂

/-- `GridRun`, counting the barriers passed, with block `b` starting in epoch
`e b`. -/
inductive GridRunN (e : Nat → Nat) :
    Nat → Nat → Mem Loc Val → List (List L.Local) → List (Entry Loc Val) → Mem Loc Val → Prop
  | nil {b m} : GridRunN e 0 b m [] [] m
  | cons {n₁ n₂ b m cs bs log₁ m₁ log₂ m₂} : BlockRunN L b n₁ (e b) m cs log₁ m₁ →
      GridRunN e n₂ (b + 1) m₁ bs log₂ m₂ →
      GridRunN e (n₁ + n₂) b m (cs :: bs) (log₁ ++ log₂) m₂

/-- Block `b` moves on to its next epoch; the other blocks keep theirs. -/
def bump (e : Nat → Nat) (b : Nat) : Nat → Nat :=
  fun b' => if b' = b then e b' + 1 else e b'

variable {L}

theorem BlockRun.toN {b k m cs log m'} (h : BlockRun L b k m cs log m') :
    ∃ n, BlockRunN L b n k m cs log m' := by
  induction h with
  | finish hp hd => exact ⟨0, .finish hp hd⟩
  | sync hp hb _ ih =>
    obtain ⟨n, h⟩ := ih
    exact ⟨n + 1, .sync hp hb h⟩

theorem GridRun.toN {b m bs log m'} (h : GridRun L b m bs log m') :
    ∃ n, GridRunN L (fun _ => 0) n b m bs log m' := by
  induction h with
  | nil => exact ⟨0, .nil⟩
  | cons hb _ ih =>
    obtain ⟨n₁, h₁⟩ := hb.toN
    obtain ⟨n₂, h₂⟩ := ih
    exact ⟨n₁ + n₂, .cons h₁ h₂⟩

theorem GridRunN.congr {e e' n b₀ m bs log m'} (h : GridRunN L e n b₀ m bs log m')
    (he : ∀ b, b₀ ≤ b → e' b = e b) : GridRunN L e' n b₀ m bs log m' := by
  induction h with
  | nil => exact .nil
  | @cons n₁ n₂ b m cs bs log₁ m₁ log₂ m₂ hbr _ ih =>
    refine .cons ?_ (ih fun b' hb' => he b' (by omega))
    rw [he b (Nat.le_refl b)]
    exact hbr

/-! ## Where log entries come from -/

theorem Segment.entry {b t k m c log m' c'} (h : Segment L b t k m c log m' c') :
    ∀ x ∈ log, x.blk = b ∧ x.thr = t ∧ x.epoch = k := by
  induction h with
  | stop => simp
  | step _ _ _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨rfl, rfl, rfl⟩
    · exact ih x hx

theorem Phase.entry {b k t m cs log m' cs'} (h : Phase L b k t m cs log m' cs') :
    ∀ x ∈ log, x.blk = b ∧ x.epoch = k ∧ t ≤ x.thr := by
  induction h with
  | nil => simp
  | cons hs _ ih =>
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨h₁, h₂, h₃⟩ := hs.entry x hx
      exact ⟨h₁, h₃, by omega⟩
    · obtain ⟨h₁, h₂, h₃⟩ := ih x hx
      exact ⟨h₁, h₂, by omega⟩

theorem BlockRunN.entry {b n k m cs log m'} (h : BlockRunN L b n k m cs log m') :
    ∀ x ∈ log, x.blk = b := by
  induction h with
  | finish hp _ => exact fun x hx => (hp.entry x hx).1
  | sync hp _ _ ih =>
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact (hp.entry x hx).1
    · exact ih x hx

/-! ## Running after an independent access

A run whose accesses are all independent of `a` can also be run after `a`:
with the same log, ending in its old final memory updated by `a`.  And if `a` is
possible before the run, it is still possible after it. -/

section Shift

variable {a : Access Loc Val}

theorem Segment.shift {b t k m c log m' c'} (h : Segment L b t k m c log m' c')
    (hi : ∀ x ∈ log, Indep a x.acc) :
    Segment L b t k (Access.apply m a) c log (Access.apply m' a) c' := by
  induction h with
  | stop hs => exact .stop hs
  | @step m c x c₁ log m' c' hst hx _ ih =>
    have hix : Indep a x := hi _ (List.mem_cons_self ..)
    refine .step hst ((hix.allowed_apply m).2 hx) ?_
    rw [hix.apply_comm]
    exact ih fun y hy => hi y (List.mem_cons_of_mem _ hy)

theorem Phase.shift {b k t m cs log m' cs'} (h : Phase L b k t m cs log m' cs')
    (hi : ∀ x ∈ log, Indep a x.acc) :
    Phase L b k t (Access.apply m a) cs log (Access.apply m' a) cs' := by
  induction h with
  | nil => exact .nil
  | cons hs _ ih =>
    exact .cons (hs.shift fun x hx => hi x (List.mem_append_left _ hx))
      (ih fun x hx => hi x (List.mem_append_right _ hx))

theorem BlockRunN.shift {b n k m cs log m'} (h : BlockRunN L b n k m cs log m')
    (hi : ∀ x ∈ log, Indep a x.acc) :
    BlockRunN L b n k (Access.apply m a) cs log (Access.apply m' a) := by
  induction h with
  | finish hp hd => exact .finish (hp.shift hi) hd
  | sync hp hb _ ih =>
    exact .sync (hp.shift fun x hx => hi x (List.mem_append_left _ hx)) hb
      (ih fun x hx => hi x (List.mem_append_right _ hx))

theorem Segment.allowed {b t k m c log m' c'} (h : Segment L b t k m c log m' c')
    (hi : ∀ x ∈ log, Indep a x.acc) (ha : Access.Allowed m a) : Access.Allowed m' a := by
  induction h with
  | stop => exact ha
  | step _ _ _ ih =>
    exact ih (fun y hy => hi y (List.mem_cons_of_mem _ hy))
      ((hi _ (List.mem_cons_self ..)).allowed_of _ ha)

theorem Phase.allowed {b k t m cs log m' cs'} (h : Phase L b k t m cs log m' cs')
    (hi : ∀ x ∈ log, Indep a x.acc) (ha : Access.Allowed m a) : Access.Allowed m' a := by
  induction h with
  | nil => exact ha
  | cons hs _ ih =>
    exact ih (fun x hx => hi x (List.mem_append_right _ hx))
      (hs.allowed (fun x hx => hi x (List.mem_append_left _ hx)) ha)

theorem BlockRunN.allowed {b n k m cs log m'} (h : BlockRunN L b n k m cs log m')
    (hi : ∀ x ∈ log, Indep a x.acc) (ha : Access.Allowed m a) : Access.Allowed m' a := by
  induction h with
  | finish hp _ => exact hp.allowed hi ha
  | sync hp _ _ ih =>
    exact ih (fun x hx => hi x (List.mem_append_right _ hx))
      (hp.allowed (fun x hx => hi x (List.mem_append_left _ hx)) ha)

end Shift

/-! ## Thread steps -/

section ThreadStep

variable (hL : L.WellBehaved)
include hL

/-- A thread that can step has its first step in the sequential run. -/
theorem Phase.first {b k t m cs log m' cs'} (h : Phase L b k t m cs log m' cs')
    {i c a c'} (hc : cs[i]? = some c) (hst : L.step c a c') :
    ∃ a₁ c₁, L.step c a₁ c₁ ∧ (⟨b, t + i, k, a₁⟩ : Entry Loc Val) ∈ log := by
  induction h generalizing i with
  | nil => simp at hc
  | @cons t m c₀ cs₀ logS m₁ c₀' logR m₂ cs₀' hs _ ih =>
    cases i with
    | zero =>
      simp at hc
      subst hc
      cases hs with
      | stop hstop => exact absurd hst (hL.stopped_nostep hstop)
      | step hst₁ _ _ => exact ⟨_, _, hst₁, List.mem_append_left _ (by simp)⟩
    | succ i =>
      simp at hc
      obtain ⟨a₁, c₁, h₁, hm⟩ := ih hc
      refine ⟨a₁, c₁, h₁, List.mem_append_right _ ?_⟩
      have : t + 1 + i = t + (i + 1) := by omega
      rwa [this] at hm

theorem BlockRunN.first {b n k m cs log m'} (h : BlockRunN L b n k m cs log m')
    {i c a c'} (hc : cs[i]? = some c) (hst : L.step c a c') :
    ∃ a₁ c₁, L.step c a₁ c₁ ∧ (⟨b, i, k, a₁⟩ : Entry Loc Val) ∈ log := by
  cases h with
  | finish hp _ =>
    obtain ⟨a₁, c₁, h₁, hm⟩ := hp.first hL hc hst
    exact ⟨a₁, c₁, h₁, by simpa using hm⟩
  | sync hp _ _ =>
    obtain ⟨a₁, c₁, h₁, hm⟩ := hp.first hL hc hst
    exact ⟨a₁, c₁, h₁, List.mem_append_left _ (by simpa using hm)⟩

theorem GridRunN.first {e n b₀ m bs log m'} (h : GridRunN L e n b₀ m bs log m')
    {j cs i c a c'} (hb : bs[j]? = some cs) (hc : cs[i]? = some c) (hst : L.step c a c') :
    ∃ a₁ c₁, L.step c a₁ c₁ ∧ (⟨b₀ + j, i, e (b₀ + j), a₁⟩ : Entry Loc Val) ∈ log := by
  induction h generalizing j with
  | nil => simp at hb
  | @cons n₁ n₂ b m cs₀ bs₀ logB m₁ logG m₂ hbr _ ih =>
    cases j with
    | zero =>
      simp at hb
      subst hb
      obtain ⟨a₁, c₁, h₁, hm⟩ := hbr.first hL hc hst
      exact ⟨a₁, c₁, h₁, List.mem_append_left _ (by simpa using hm)⟩
    | succ j =>
      simp at hb
      obtain ⟨a₁, c₁, h₁, hm⟩ := ih hb
      refine ⟨a₁, c₁, h₁, List.mem_append_right _ ?_⟩
      have : b + 1 + j = b + (j + 1) := by omega
      rwa [this] at hm

/-- Moving thread `t + i`'s next step to the front of a phase. -/
theorem Phase.rotate {b k t m cs log m' cs'} (h : Phase L b k t m cs log m' cs')
    {i c a c'} (hc : cs[i]? = some c) (hst : L.step c a c') (ha : Access.Allowed m a)
    (hi : ∀ x ∈ log, x.thr ≠ t + i → Indep a x.acc) :
    ∃ log₁ log₂, log = log₁ ++ ⟨b, t + i, k, a⟩ :: log₂ ∧
      Phase L b k t (Access.apply m a) (cs.set i c') (log₁ ++ log₂) m' cs' := by
  induction h generalizing i with
  | nil => simp at hc
  | @cons t m c₀ cs₀ logS m₁ c₀' logR m₂ cs₀' hs hr ih =>
    cases i with
    | zero =>
      simp at hc
      subst hc
      cases hs with
      | stop hstop => exact absurd hst (hL.stopped_nostep hstop)
      | @step _ _ a₁ c₁ logS' _ _ hst₁ ha₁ hs' =>
        obtain ⟨rfl, rfl⟩ := hL.step_det hst₁ hst ha₁ ha
        exact ⟨[], logS' ++ logR, by simp, by simpa using Phase.cons hs' hr⟩
    | succ i =>
      simp at hc
      have hiS : ∀ x ∈ logS, Indep a x.acc := fun x hx =>
        hi x (List.mem_append_left _ hx) (by have := (hs.entry x hx).2.1; omega)
      obtain ⟨log₁, log₂, hlog, hr'⟩ := ih hc (hs.allowed hiS ha) (fun x hx hne =>
        hi x (List.mem_append_right _ hx) (by omega))
      refine ⟨logS ++ log₁, log₂, ?_, ?_⟩
      · have : t + 1 + i = t + (i + 1) := by omega
        rw [hlog, this]
        simp
      · simpa using Phase.cons (hs.shift hiS) hr'

theorem BlockRunN.rotate {b n k m cs log m'} (h : BlockRunN L b n k m cs log m')
    {i c a c'} (hc : cs[i]? = some c) (hst : L.step c a c') (ha : Access.Allowed m a)
    (hi : ∀ x ∈ log, x.epoch = k → x.thr ≠ i → Indep a x.acc) :
    ∃ log₁ log₂, log = log₁ ++ ⟨b, i, k, a⟩ :: log₂ ∧
      BlockRunN L b n k (Access.apply m a) (cs.set i c') (log₁ ++ log₂) m' := by
  cases h with
  | finish hp hd =>
    obtain ⟨log₁, log₂, hlog, hp'⟩ := hp.rotate hL hc hst ha (fun x hx hne =>
      hi x hx (hp.entry x hx).2.1 (by simpa using hne))
    exact ⟨log₁, log₂, by simpa using hlog, .finish hp' hd⟩
  | @sync n k m cs logP m₁ cs' cs'' logR m₂ hp hb hr =>
    obtain ⟨log₁, log₂, hlog, hp'⟩ := hp.rotate hL hc hst ha (fun x hx hne =>
      hi x (List.mem_append_left _ hx) (hp.entry x hx).2.1 (by simpa using hne))
    refine ⟨log₁, log₂ ++ logR, ?_, ?_⟩
    · rw [hlog]
      simp
    · simpa using BlockRunN.sync hp' hb hr

/-- Moving the next step of thread `i` of block `b₀ + j` to the front of a grid
run.  Everything that happens before it in the sequential run must be
independent of it. -/
theorem GridRunN.rotate {e n b₀ m bs log m'} (h : GridRunN L e n b₀ m bs log m')
    {j cs i c a c'} (hb : bs[j]? = some cs) (hc : cs[i]? = some c) (hst : L.step c a c')
    (ha : Access.Allowed m a)
    (hi : ∀ x ∈ log, (x.blk ≠ b₀ + j ∨ (x.thr ≠ i ∧ x.epoch = e (b₀ + j))) → Indep a x.acc) :
    ∃ log₁ log₂, log = log₁ ++ ⟨b₀ + j, i, e (b₀ + j), a⟩ :: log₂ ∧
      GridRunN L e n b₀ (Access.apply m a) (bs.set j (cs.set i c')) (log₁ ++ log₂) m' := by
  induction h generalizing j with
  | nil => simp at hb
  | @cons n₁ n₂ b m cs₀ bs₀ logB m₁ logG m₂ hbr hgr ih =>
    cases j with
    | zero =>
      simp at hb
      subst hb
      obtain ⟨log₁, log₂, hlog, hbr'⟩ := hbr.rotate hL hc hst ha (fun x hx hep hne =>
        hi x (List.mem_append_left _ hx) (.inr ⟨hne, by simpa using hep⟩))
      refine ⟨log₁, log₂ ++ logG, ?_, ?_⟩
      · rw [hlog]
        simp
      · simpa using GridRunN.cons hbr' hgr
    | succ j =>
      simp at hb
      have hiB : ∀ x ∈ logB, Indep a x.acc := fun x hx =>
        hi x (List.mem_append_left _ hx) (.inl (by rw [hbr.entry x hx]; omega))
      have harith : b + 1 + j = b + (j + 1) := by omega
      obtain ⟨log₁, log₂, hlog, hgr'⟩ := ih hb (hbr.allowed hiB ha) (fun x hx hx' =>
        hi x (List.mem_append_right _ hx) (by rw [← harith]; exact hx'))
      refine ⟨logB ++ log₁, log₂, ?_, ?_⟩
      · rw [hlog, harith]
        simp
      · simpa using GridRunN.cons (hbr.shift hiB) hgr'

end ThreadStep

/-! ## Barrier steps, progress and the end of a run -/

theorem Forall₂.exists_of_mem_left {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : Smallstep.Forall₂ R l₁ l₂) : ∀ a ∈ l₁, ∃ b, R a b := by
  induction h with
  | nil => simp
  | cons hr _ ih =>
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, hr⟩
    · exact ih a ha

/-- A phase whose threads cannot step changes nothing, and all of its threads
are stopped. -/
theorem Phase.nostep {b k t m cs log m' cs'} (h : Phase L b k t m cs log m' cs')
    (hn : ∀ c ∈ cs, ∀ a c', ¬ L.step c a c') :
    log = [] ∧ m' = m ∧ cs' = cs ∧ ∀ c ∈ cs, L.done c ∨ ∃ c', L.barrier c c' := by
  induction h with
  | nil => simp
  | cons hs _ ih =>
    cases hs with
    | stop hstop =>
      obtain ⟨rfl, rfl, rfl, hall⟩ := ih (fun c hc => hn c (List.mem_cons_of_mem _ hc))
      refine ⟨rfl, rfl, rfl, ?_⟩
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hstop
      · exact hall c hc
    | step hst _ _ => exact absurd hst (hn _ (List.mem_cons_self ..) _ _)

section Barrier

variable (hL : L.WellBehaved)
include hL

/-- A block whose threads all wait at a barrier passes it: its sequential run
is the rest of its run from the next epoch on. -/
theorem BlockRunN.barrier {b n k m cs log m'} (h : BlockRunN L b n k m cs log m') {cs'}
    (hne : cs ≠ []) (hb : Smallstep.Forall₂ L.barrier cs cs') :
    ∃ n', n = n' + 1 ∧ BlockRunN L b n' (k + 1) m cs' log m' := by
  have hn : ∀ c ∈ cs, ∀ a c', ¬ L.step c a c' := fun c hc _ _ hst => by
    obtain ⟨_, hbc⟩ := Forall₂.exists_of_mem_left hb c hc
    exact hL.barrier_nostep hbc hst
  cases h with
  | finish hp hd =>
    obtain ⟨rfl, rfl, rfl, -⟩ := hp.nostep hn
    exact absurd (done_barrier_nil hL hd hb).1 hne
  | sync hp hb' hr =>
    obtain ⟨rfl, rfl, rfl, -⟩ := hp.nostep hn
    rw [hL.barriers_det hb' hb] at hr
    exact ⟨_, rfl, by simpa using hr⟩

theorem GridRunN.barrier {e n b₀ m bs log m'} (h : GridRunN L e n b₀ m bs log m')
    {j cs cs'} (hb : bs[j]? = some cs) (hne : cs ≠ []) (hbar : Smallstep.Forall₂ L.barrier cs cs') :
    ∃ n', n = n' + 1 ∧ GridRunN L (bump e (b₀ + j)) n' b₀ m (bs.set j cs') log m' := by
  induction h generalizing j with
  | nil => simp at hb
  | @cons n₁ n₂ b m cs₀ bs₀ logB m₁ logG m₂ hbr hgr ih =>
    cases j with
    | zero =>
      simp at hb
      subst hb
      obtain ⟨n', rfl, hbr'⟩ := hbr.barrier hL hne hbar
      refine ⟨n' + n₂, by omega, ?_⟩
      simp only [List.set_cons_zero, Nat.add_zero]
      refine .cons ?_ (hgr.congr fun b' hb' => ?_)
      · simpa [bump] using hbr'
      · have : b' ≠ b := by omega
        simp [bump, this]
    | succ j =>
      simp at hb
      obtain ⟨n', rfl, hgr'⟩ := ih hb
      refine ⟨n₁ + n', by omega, ?_⟩
      have harith : b + 1 + j = b + (j + 1) := by omega
      rw [harith] at hgr'
      simp only [List.set_cons_succ]
      refine .cons ?_ hgr'
      have : bump e (b + (j + 1)) b = e b := by simp [bump]
      rw [this]
      exact hbr

/-- A block whose threads are all done changes nothing. -/
theorem BlockRunN.done_mem {b n k m cs log m'} (h : BlockRunN L b n k m cs log m')
    (hd : ∀ c ∈ cs, L.done c) : m' = m := by
  have hn : ∀ cs : List L.Local, (∀ c ∈ cs, L.done c) → ∀ c ∈ cs, ∀ a c', ¬ L.step c a c' :=
    fun _ hd c hc _ _ => hL.done_nostep (hd c hc)
  induction h with
  | finish hp _ => exact (hp.nostep (hn _ hd)).2.1
  | sync hp hb _ ih =>
    obtain ⟨rfl, rfl, rfl, -⟩ := hp.nostep (hn _ hd)
    obtain ⟨rfl, rfl⟩ := done_barrier_nil hL hd hb
    exact ih (by simp)

/-- A grid whose threads are all done changes nothing. -/
theorem GridRunN.final {e n b₀ m bs log m'} (h : GridRunN L e n b₀ m bs log m')
    (hf : PFinal L ⟨m, bs⟩) : m' = m := by
  induction h with
  | nil => rfl
  | cons hbr _ ih =>
    have h₁ := hbr.done_mem hL (hf _ (List.mem_cons_self ..))
    subst h₁
    exact ih fun cs' hcs' => hf cs' (List.mem_cons_of_mem _ hcs')

omit hL in
theorem PStep.cons {m bs s' cs₀} (h : PStep L ⟨m, bs⟩ s') :
    PStep L ⟨m, cs₀ :: bs⟩ ⟨s'.mem, cs₀ :: s'.blocks⟩ := by
  cases h with
  | @thread m bs b cs t c a c' hb hc hst ha =>
    exact PStep.thread (b := b + 1) (by simpa using hb) hc hst ha
  | @barrier m bs b cs cs' hb hne hbar =>
    exact PStep.barrier (b := b + 1) (by simpa using hb) hne hbar

/-- The sequential run tells which parallel step is possible next. -/
theorem GridRunN.progress {e n b₀ m bs log m'} (h : GridRunN L e n b₀ m bs log m') :
    PFinal L ⟨m, bs⟩ ∨ ∃ s', PStep L ⟨m, bs⟩ s' := by
  induction h with
  | nil => exact .inl (by simp [PFinal])
  | @cons n₁ n₂ b m cs bs logB m₁ logG m₂ hbr hgr ih =>
    by_cases hdone : ∀ c ∈ cs, L.done c
    · rw [hbr.done_mem hL hdone] at ih
      rcases ih with hf | ⟨s', hs'⟩
      · left
        intro cs' hcs' c hc
        rcases List.mem_cons.1 hcs' with rfl | hcs'
        · exact hdone c hc
        · exact hf cs' hcs' c hc
      · exact .inr ⟨_, hs'.cons⟩
    · right
      by_cases hstep : ∃ (i : Nat) (c : L.Local) (a : Access Loc Val) (c' : L.Local),
          cs[i]? = some c ∧ L.step c a c'
      · obtain ⟨i, c, a, c', hc, hst⟩ := hstep
        obtain ⟨a₂, c₂, hst₂, ha₂⟩ : ∃ a₂ c₂, L.step c a₂ c₂ ∧ Access.Allowed m a₂ := by
          cases a with
          | nop => exact ⟨_, _, hst, trivial⟩
          | write => exact ⟨_, _, hst, trivial⟩
          | read l v =>
            obtain ⟨c₂, h₂⟩ := hL.receptive (m l) hst
            exact ⟨_, _, h₂, rfl⟩
        exact ⟨_, PStep.thread (b := 0) (by simp) hc hst₂ ha₂⟩
      · have hn : ∀ c ∈ cs, ∀ a c', ¬ L.step c a c' := by
          intro c hc a c' hst
          obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hc
          exact hstep ⟨i, c, a, c', hi, hst⟩
        cases hbr with
        | finish hp hd =>
          obtain ⟨-, -, rfl, -⟩ := hp.nostep hn
          exact absurd hd hdone
        | sync hp hb _ =>
          obtain ⟨-, -, hcs, -⟩ := hp.nostep hn
          rw [hcs] at hb
          have hne : cs ≠ [] := by
            rintro rfl
            exact hdone (by simp)
          exact ⟨_, PStep.barrier (b := 0) (by simp) hne hb⟩

/-- Every parallel step shortens the sequential run from the current state:
by one log entry for a thread step, by one barrier for a barrier step. -/
theorem GridRunN.step {e n log m'} {s s' : PState L}
    (h : GridRunN L e n 0 s.mem s.blocks log m') (hr : RaceFree log) (hs : PStep L s s') :
    ∃ e' n' log', GridRunN L e' n' 0 s'.mem s'.blocks log' m' ∧ RaceFree log' ∧
      log'.length + n' < log.length + n := by
  cases hs with
  | @thread m bs b cs t c a c' hb hc hst ha =>
    change GridRunN L e n 0 m bs log m' at h
    obtain ⟨a₁, c₁, hst₁, hmem⟩ := h.first hL hb hc hst
    have hshape := (hL.determ hst hst₁).1
    obtain ⟨log₁, log₂, hlog, h'⟩ := h.rotate hL hb hc hst ha (fun x hx hcon =>
      Indep.of_sameShape hshape (indep_of_raceFree hr hmem hx
        (hcon.imp Ne.symm fun ⟨h₁, h₂⟩ => ⟨Ne.symm h₁, h₂.symm⟩)))
    refine ⟨e, n, log₁ ++ log₂, h', ?_, ?_⟩
    · have sub : ∀ x ∈ log₁ ++ log₂, x ∈ log := fun x hx => by
        rw [hlog]
        rcases List.mem_append.1 hx with hx | hx
        · exact List.mem_append_left _ hx
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)
      exact fun x₁ hx₁ x₂ hx₂ => hr x₁ (sub x₁ hx₁) x₂ (sub x₂ hx₂)
    · simp only [hlog, List.length_append, List.length_cons]
      omega
  | @barrier m bs b cs cs' hb hne hbar =>
    change GridRunN L e n 0 m bs log m' at h
    obtain ⟨n', rfl, h'⟩ := h.barrier hL hb hne hbar
    exact ⟨_, n', log, h', hr, by omega⟩

end Barrier

/-! ## The theorem -/

/-- **Schedule independence.**  If the sequential run is defined, every
interleaving terminates, none gets stuck (no deadlock, no undefined step), and
every complete one ends with the memory of the sequential run. -/
theorem schedule_independence (hL : L.WellBehaved) {bs : List (List L.Local)}
    {m m' : Mem Loc Val} (h : KernelSeq L bs m m') :
    (∃ N, ∀ n s, StepsN (PStep L) n ⟨m, bs⟩ s → n ≤ N) ∧
    (∀ s, ReflTransGen (PStep L) ⟨m, bs⟩ s → PFinal L s ∨ ∃ s', PStep L s s') ∧
    (∀ s, ReflTransGen (PStep L) ⟨m, bs⟩ s → PFinal L s → s.mem = m') := by
  obtain ⟨log₀, hg, hr₀⟩ := h
  obtain ⟨n₀, hg₀⟩ := hg.toN
  have inv : ∀ s, ReflTransGen (PStep L) ⟨m, bs⟩ s →
      ∃ e n log, GridRunN L e n 0 s.mem s.blocks log m' ∧ RaceFree log := by
    intro s hs
    induction hs with
    | refl => exact ⟨_, n₀, log₀, hg₀, hr₀⟩
    | tail _ hst ih =>
      obtain ⟨e, n, log, h, hr⟩ := ih
      obtain ⟨e', n', log', h', hr', -⟩ := GridRunN.step hL h hr hst
      exact ⟨e', n', log', h', hr'⟩
  refine ⟨⟨log₀.length + n₀, ?_⟩, ?_, ?_⟩
  · have bound : ∀ k (s s'' : PState L), StepsN (PStep L) k s s'' →
        ∀ e n log, GridRunN L e n 0 s.mem s.blocks log m' → RaceFree log →
          k ≤ log.length + n := by
      intro k s s'' hk
      induction hk with
      | zero => intros; omega
      | succ hst _ ih =>
        intro e n log h hr
        obtain ⟨e', n', log', h', hr', hlt⟩ := GridRunN.step hL h hr hst
        have := ih e' n' log' h' hr'
        omega
    intro k s hk
    exact bound k _ s hk _ n₀ log₀ hg₀ hr₀
  · intro s hs
    obtain ⟨e, n, log, h, -⟩ := inv s hs
    exact h.progress hL
  · intro s hs hf
    obtain ⟨e, n, log, h, -⟩ := inv s hs
    exact (h.final hL hf).symm

end SPMD

end
