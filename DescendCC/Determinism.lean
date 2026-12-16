module

public import DescendCC.Kernel

/-!
# Determinism of the sequential semantics

If threads are well behaved, a sequential kernel run is determined by its
initial memory and thread states (`KernelSeq.det`).  The proof goes up the
structure of the run: segments, phases, blocks, grids.  Race freedom is not
needed.
-/

@[expose] public section

namespace SPMD

open Smallstep

variable {Loc Val : Type} {L : ThreadLang Loc Val}

namespace ThreadLang.WellBehaved

variable (hL : L.WellBehaved)
include hL

/-- Two steps from the same state that are both possible in the same memory
make the same access and reach the same state. -/
theorem step_det {m : Mem Loc Val} {c a₁ c₁ a₂ c₂} (h₁ : L.step c a₁ c₁) (h₂ : L.step c a₂ c₂)
    (ha₁ : Access.Allowed m a₁) (ha₂ : Access.Allowed m a₂) : a₁ = a₂ ∧ c₁ = c₂ := by
  obtain ⟨hs, hc⟩ := hL.determ h₁ h₂
  have : a₁ = a₂ := by
    cases a₁ <;> cases a₂ <;> simp_all [Access.SameShape, Access.Allowed]
  exact ⟨this, hc this⟩

/-- A waiting or finished thread does not step. -/
theorem stopped_nostep {c a c₁} (hs : L.done c ∨ ∃ c', L.barrier c c') : ¬ L.step c a c₁ := by
  rcases hs with hd | ⟨c', hb⟩
  · exact hL.done_nostep hd
  · exact hL.barrier_nostep hb

theorem barriers_det {cs cs₁ cs₂ : List L.Local} (h₁ : Smallstep.Forall₂ L.barrier cs cs₁)
    (h₂ : Smallstep.Forall₂ L.barrier cs cs₂) : cs₁ = cs₂ := by
  induction h₁ generalizing cs₂ with
  | nil => cases h₂; rfl
  | cons hb _ ih =>
    cases h₂ with
    | cons hb' h' => rw [hL.barrier_determ hb hb', ih h']

end ThreadLang.WellBehaved

/-- After a phase, the threads of a block cannot both all be done and all wait
at a barrier, unless the block has no threads. -/
theorem done_barrier_nil (hL : L.WellBehaved) {cs cs' : List L.Local} (hd : ∀ c ∈ cs, L.done c)
    (hb : Smallstep.Forall₂ L.barrier cs cs') : cs = [] ∧ cs' = [] := by
  cases hb with
  | nil => exact ⟨rfl, rfl⟩
  | cons hb _ => exact absurd hb (hL.done_nobarrier (hd _ (List.mem_cons_self ..)))

variable [DecidableEq Loc]

theorem Segment.det (hL : L.WellBehaved) {b t k m c log₁ m₁ c₁ log₂ m₂ c₂}
    (h₁ : Segment L b t k m c log₁ m₁ c₁) (h₂ : Segment L b t k m c log₂ m₂ c₂) :
    log₁ = log₂ ∧ m₁ = m₂ ∧ c₁ = c₂ := by
  induction h₁ generalizing log₂ m₂ c₂ with
  | stop hs =>
    cases h₂ with
    | stop => exact ⟨rfl, rfl, rfl⟩
    | step hst _ _ => exact absurd hst (hL.stopped_nostep hs)
  | step hst ha _ ih =>
    cases h₂ with
    | stop hs => exact absurd hst (hL.stopped_nostep hs)
    | step hst' ha' h' =>
      obtain ⟨rfl, rfl⟩ := hL.step_det hst hst' ha ha'
      obtain ⟨rfl, rfl, rfl⟩ := ih h'
      exact ⟨rfl, rfl, rfl⟩

theorem Phase.det (hL : L.WellBehaved) {b k t m cs log₁ m₁ cs₁ log₂ m₂ cs₂}
    (h₁ : Phase L b k t m cs log₁ m₁ cs₁) (h₂ : Phase L b k t m cs log₂ m₂ cs₂) :
    log₁ = log₂ ∧ m₁ = m₂ ∧ cs₁ = cs₂ := by
  induction h₁ generalizing log₂ m₂ cs₂ with
  | nil => cases h₂; exact ⟨rfl, rfl, rfl⟩
  | cons hs _ ih =>
    cases h₂ with
    | cons hs' h' =>
      obtain ⟨rfl, rfl, rfl⟩ := Segment.det hL hs hs'
      obtain ⟨rfl, rfl, rfl⟩ := ih h'
      exact ⟨rfl, rfl, rfl⟩

/-- A block without threads does not change memory. -/
theorem BlockRun.mem_eq_of_nil {b k m cs log m'} (h : BlockRun L b k m cs log m') (hcs : cs = []) :
    m' = m := by
  induction h with
  | finish hp _ => subst hcs; cases hp; rfl
  | sync hp hb _ ih =>
    subst hcs
    cases hp
    cases hb
    exact ih rfl

theorem BlockRun.det (hL : L.WellBehaved) {b k m cs log₁ m₁ log₂ m₂}
    (h₁ : BlockRun L b k m cs log₁ m₁) (h₂ : BlockRun L b k m cs log₂ m₂) : m₁ = m₂ := by
  induction h₁ generalizing log₂ m₂ with
  | finish hp hd =>
    cases h₂ with
    | finish hp' _ => exact (Phase.det hL hp hp').2.1
    | sync hp' hb hr =>
      obtain ⟨rfl, rfl, rfl⟩ := Phase.det hL hp hp'
      obtain ⟨-, rfl⟩ := done_barrier_nil hL hd hb
      exact (hr.mem_eq_of_nil rfl).symm
  | sync hp hb hr ih =>
    cases h₂ with
    | finish hp' hd =>
      obtain ⟨rfl, rfl, rfl⟩ := Phase.det hL hp hp'
      obtain ⟨-, rfl⟩ := done_barrier_nil hL hd hb
      exact hr.mem_eq_of_nil rfl
    | sync hp' hb' hr' =>
      obtain ⟨rfl, rfl, rfl⟩ := Phase.det hL hp hp'
      rw [hL.barriers_det hb hb'] at ih
      exact ih hr'

theorem GridRun.det (hL : L.WellBehaved) {b m bs log₁ m₁ log₂ m₂}
    (h₁ : GridRun L b m bs log₁ m₁) (h₂ : GridRun L b m bs log₂ m₂) : m₁ = m₂ := by
  induction h₁ generalizing log₂ m₂ with
  | nil => cases h₂; rfl
  | cons hb _ ih =>
    cases h₂ with
    | cons hb' h' =>
      rw [BlockRun.det hL hb hb'] at ih
      exact ih h'

/-- The sequential semantics of a kernel launch is deterministic. -/
theorem KernelSeq.det (hL : L.WellBehaved) {bs : List (List L.Local)} {m m₁ m₂ : Mem Loc Val}
    (h₁ : KernelSeq L bs m m₁) (h₂ : KernelSeq L bs m m₂) : m₁ = m₂ :=
  GridRun.det hL h₁.choose_spec.1 h₂.choose_spec.1

end SPMD

end
