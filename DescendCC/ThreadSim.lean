module

public import DescendCC.Kernel

/-!
# Per-thread simulations

What a compiler pass between two thread languages has to provide (`ThreadSim`),
and the theorem that lifts it to whole kernel launches
(`kernelSeq_of_threadSim`).  Because the source and the target make the same
memory accesses in the same epochs, race freedom carries over: the pass never
has to reason about other threads.
-/

@[expose] public section

namespace SPMD

open Smallstep

variable {Loc Val : Type} [DecidableEq Loc]

/-- What the compiler proof provides for one thread: every source step is
matched by target steps that make the same memory access, plus any number that
touch no memory (index arithmetic for views, for example).  Waiting at a barrier
and finishing are matched too.  Both languages use the same memory layout; a
compiler that changes the layout needs a memory relation here instead. -/
structure ThreadSim (L₁ L₂ : ThreadLang Loc Val) where
  R : L₁.Local → L₂.Local → Prop
  step : ∀ {c₁ a c₁' c₂}, R c₁ c₂ → L₁.step c₁ a c₁' →
    ∃ c₂', L₂.Run c₂ a.toList c₂' ∧ R c₁' c₂'
  barrier : ∀ {c₁ c₁' c₂}, R c₁ c₂ → L₁.barrier c₁ c₁' →
    ∃ c₂ₐ c₂', L₂.Run c₂ [] c₂ₐ ∧ L₂.barrier c₂ₐ c₂' ∧ R c₁' c₂'
  done : ∀ {c₁ c₂}, R c₁ c₂ → L₁.done c₁ → ∃ c₂', L₂.Run c₂ [] c₂' ∧ L₂.done c₂'

/-! ## Runs that do not have to stop

A source segment ends where the source thread stops, but the target thread may
still have to take steps that touch no memory before it stops too.  So the
target is first run with `Exec`, which may end anywhere, and only then stopped
(`Exec.segment`). -/

/-- Thread `t` of block `b` in epoch `k` runs alone from `c` to `c'`, logging its
accesses, and need not stop at `c'`. -/
inductive Exec (L : ThreadLang Loc Val) (b t k : Nat) :
    Mem Loc Val → L.Local → List (Entry Loc Val) → Mem Loc Val → L.Local → Prop
  | refl {m c} : Exec L b t k m c [] m c
  | step {m c a c₁ log m' c'} : L.step c a c₁ → Access.Allowed m a →
      Exec L b t k (Access.apply m a) c₁ log m' c' →
      Exec L b t k m c (⟨b, t, k, a⟩ :: log) m' c'

namespace Exec

variable {L : ThreadLang Loc Val} {b t k : Nat}

theorem trans {m c log₁ m₁ c₁ log₂ m₂ c₂} (h₁ : Exec L b t k m c log₁ m₁ c₁)
    (h₂ : Exec L b t k m₁ c₁ log₂ m₂ c₂) : Exec L b t k m c (log₁ ++ log₂) m₂ c₂ := by
  induction h₁ with
  | refl => exact h₂
  | step hst ha _ ih => exact .step hst ha (ih h₂)

theorem segment {m c log m' c'} (h : Exec L b t k m c log m' c')
    (hs : L.done c' ∨ ∃ c'', L.barrier c' c'') : Segment L b t k m c log m' c' := by
  induction h with
  | refl => exact .stop hs
  | step hst ha _ ih => exact .step hst ha (ih hs)

end Exec

/-- The accesses a target thread makes while it follows one source step.  If
the source step makes access `a`, the target makes `a` once and otherwise only
steps that touch no memory. -/
theorem ThreadLang.Run.exec {L : ThreadLang Loc Val} {b t k : Nat} {c acc c'}
    (h : L.Run c acc c') :
    ∀ {a : Access Loc Val} {m : Mem Loc Val}, acc = a.toList → Access.Allowed m a →
      ∃ log, Exec L b t k m c log (Access.apply m a) c' ∧
        ∀ e ∈ log, (∃ l, e.acc.loc? = some l) → e = ⟨b, t, k, a⟩ := by
  induction h with
  | refl =>
    intro a m hacc _
    cases a with
    | nop => exact ⟨[], .refl, by simp⟩
    | read => simp [Access.toList] at hacc
    | write => simp [Access.toList] at hacc
  | @step c a' c₁ acc c' hst _ ih =>
    intro a m hacc ha
    cases a' with
    | nop =>
      obtain ⟨log, hE, hlog⟩ := ih hacc ha
      refine ⟨⟨b, t, k, .nop⟩ :: log, .step hst trivial hE, ?_⟩
      intro e he hl
      rcases List.mem_cons.1 he with rfl | he
      · simp [Access.loc?] at hl
      · exact hlog e he hl
    | read l v =>
      cases a <;> simp [Access.toList] at hacc
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hacc
      obtain ⟨log, hE, hlog⟩ := ih (a := .nop) (m := m) rfl trivial
      refine ⟨⟨b, t, k, .read l v⟩ :: log, .step hst ha hE, ?_⟩
      intro e he hl
      rcases List.mem_cons.1 he with rfl | he
      · rfl
      · have := hlog e he hl
        subst this
        simp [Access.loc?] at hl
    | write l v =>
      cases a <;> simp [Access.toList] at hacc
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hacc
      obtain ⟨log, hE, hlog⟩ := ih (a := .nop) (m := Access.apply m (.write l v)) rfl trivial
      refine ⟨⟨b, t, k, .write l v⟩ :: log, .step hst ha hE, ?_⟩
      intro e he hl
      rcases List.mem_cons.1 he with rfl | he
      · rfl
      · have := hlog e he hl
        subst this
        simp [Access.loc?] at hl

/-! ## Logs -/

/-- Every access in `log₂` that touches memory is also in `log₁`. -/
def LogSub (log₂ log₁ : List (Entry Loc Val)) : Prop :=
  ∀ e ∈ log₂, (∃ l, e.acc.loc? = some l) → e ∈ log₁

omit [DecidableEq Loc] in
theorem LogSub.append {log₂ log₁ log₂' log₁' : List (Entry Loc Val)} (h : LogSub log₂ log₁)
    (h' : LogSub log₂' log₁') : LogSub (log₂ ++ log₂') (log₁ ++ log₁') := by
  intro e he hl
  rcases List.mem_append.1 he with he | he
  · exact List.mem_append_left _ (h e he hl)
  · exact List.mem_append_right _ (h' e he hl)

omit [DecidableEq Loc] in
theorem RaceFree.of_logSub {log₂ log₁ : List (Entry Loc Val)} (h : LogSub log₂ log₁)
    (hr : RaceFree log₁) : RaceFree log₂ := by
  intro e₁ he₁ e₂ he₂ hc
  have ⟨_, ⟨l, hl₁, hl₂⟩, _⟩ := hc
  exact hr e₁ (h e₁ he₁ ⟨l, hl₁⟩) e₂ (h e₂ he₂ ⟨l, hl₂⟩) hc

/-! ## Lifting, level by level -/

section Lift

variable {L₁ L₂ : ThreadLang Loc Val} (S : ThreadSim L₁ L₂)

/-- A source segment is followed by a target run that makes the same accesses. -/
theorem segment_sim {b t k m c₁ log₁ m' c₁' c₂} (h : Segment L₁ b t k m c₁ log₁ m' c₁')
    (hR : S.R c₁ c₂) :
    ∃ log₂ c₂', Exec L₂ b t k m c₂ log₂ m' c₂' ∧ S.R c₁' c₂' ∧ LogSub log₂ log₁ := by
  induction h generalizing c₂ with
  | stop => exact ⟨[], c₂, .refl, hR, by simp [LogSub]⟩
  | @step m c a c₁ log m' c' hst ha _ ih =>
    obtain ⟨c₂₁, hrun, hR₁⟩ := S.step hR hst
    obtain ⟨logA, hA, hlogA⟩ := hrun.exec (b := b) (t := t) (k := k) rfl ha
    obtain ⟨logR, c₂', hE, hR', hsub⟩ := ih hR₁
    refine ⟨logA ++ logR, c₂', hA.trans hE, hR', ?_⟩
    intro e he hl
    rcases List.mem_append.1 he with he | he
    · rw [hlogA e he hl]
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (hsub e he hl)

/-- A source phase is followed by a target phase.  How each target thread must
end is given per thread: the source end state `c₁'` is paired with some data `d`
by `P`, and the target end state must be related to `d` by `F`. -/
theorem phase_sim {D : Type} (P : L₁.Local → D → Prop) (F : D → L₂.Local → Prop)
    (hF : ∀ c₁' d c₂', P c₁' d → S.R c₁' c₂' →
      ∃ c₂ₐ, L₂.Run c₂' [] c₂ₐ ∧ (L₂.done c₂ₐ ∨ ∃ c, L₂.barrier c₂ₐ c) ∧ F d c₂ₐ)
    {b k t m cs₁ log₁ m' cs₁'} (h : Phase L₁ b k t m cs₁ log₁ m' cs₁') :
    ∀ {cs₂ ds}, Smallstep.Forall₂ S.R cs₁ cs₂ → Smallstep.Forall₂ P cs₁' ds →
      ∃ log₂ cs₂', Phase L₂ b k t m cs₂ log₂ m' cs₂' ∧ Smallstep.Forall₂ F ds cs₂' ∧
        LogSub log₂ log₁ := by
  induction h with
  | nil =>
    intro cs₂ ds hR hP
    cases hR
    cases hP
    exact ⟨[], [], .nil, .nil, by simp [LogSub]⟩
  | @cons t m c cs log₁ m₁ c' log₂ m₂ cs' hseg _ ih =>
    intro cs₂ ds hR hP
    cases hR with
    | cons hr hR =>
      cases hP with
      | cons hp hP =>
        obtain ⟨logS, c₂', hE, hR', hsub⟩ := segment_sim S hseg hr
        obtain ⟨c₂ₐ, hrun, hstop, hFd⟩ := hF _ _ _ hp hR'
        obtain ⟨logN, hN, hlogN⟩ := hrun.exec (b := b) (t := t) (k := k) (a := .nop) (m := m₁)
          rfl trivial
        obtain ⟨logR, cs₂', hph, hFs, hsubR⟩ := ih hR hP
        refine ⟨(logS ++ logN) ++ logR, c₂ₐ :: cs₂', .cons ((hE.trans hN).segment hstop) hph,
          .cons hFd hFs, ?_⟩
        rw [← List.append_nil log₁]
        refine LogSub.append (LogSub.append hsub ?_) hsubR
        intro e he hl
        have := hlogN e he hl
        subst this
        simp [Access.loc?] at hl

theorem Forall₂.refl_of_forall {α : Type} {P : α → α → Prop} :
    ∀ {l : List α}, (∀ x ∈ l, P x x) → Smallstep.Forall₂ P l l
  | [], _ => .nil
  | _ :: _, h => .cons (h _ (List.mem_cons_self ..))
      (Forall₂.refl_of_forall fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem Forall₂.forall_mem_right {α β : Type} {P : α → β → Prop} {Q : β → Prop}
    (hPQ : ∀ a b, P a b → Q b) {l₁ : List α} {l₂ : List β} (h : Smallstep.Forall₂ P l₁ l₂) :
    ∀ b ∈ l₂, Q b := by
  induction h with
  | nil => simp
  | cons hp _ ih =>
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hPQ _ _ hp
    · exact ih b hb

theorem Forall₂.choose {α β γ : Type} {Q : β → γ → Prop} {R : α → γ → Prop} {l₁ : List α}
    {l₂ : List β} (h : Smallstep.Forall₂ (fun a b => ∃ c, Q b c ∧ R a c) l₁ l₂) :
    ∃ l₃, Smallstep.Forall₂ Q l₂ l₃ ∧ Smallstep.Forall₂ R l₁ l₃ := by
  induction h with
  | nil => exact ⟨[], .nil, .nil⟩
  | cons hp _ ih =>
    obtain ⟨c, hq, hr⟩ := hp
    obtain ⟨l₃, hq', hr'⟩ := ih
    exact ⟨c :: l₃, .cons hq hq', .cons hr hr'⟩

theorem blockRun_sim {b k m cs₁ log₁ m'} (h : BlockRun L₁ b k m cs₁ log₁ m') :
    ∀ {cs₂}, Smallstep.Forall₂ S.R cs₁ cs₂ →
      ∃ log₂, BlockRun L₂ b k m cs₂ log₂ m' ∧ LogSub log₂ log₁ := by
  induction h with
  | @finish k m cs log m' cs' hp hd =>
    intro cs₂ hR
    obtain ⟨log₂, cs₂', hp₂, hF, hsub⟩ :=
      phase_sim S (fun c d => c = d ∧ L₁.done c) (fun _ c => L₂.done c)
        (fun c₁' d c₂' hP hR' => by
          obtain ⟨c₂d, hrun, hd₂⟩ := S.done hR' hP.2
          exact ⟨c₂d, hrun, .inl hd₂, hd₂⟩)
        hp hR (Forall₂.refl_of_forall fun c hc => ⟨rfl, hd c hc⟩)
    exact ⟨log₂, .finish hp₂ (Forall₂.forall_mem_right (Q := L₂.done) (fun _ _ h => h) hF), hsub⟩
  | @sync k m cs log₁ m₁ cs' cs'' log₂ m₂ hp hb _ ih =>
    intro cs₂ hR
    obtain ⟨logP, cs₂', hp₂, hF, hsubP⟩ :=
      phase_sim S L₁.barrier (fun c₁'' c₂ₐ => ∃ c₂', L₂.barrier c₂ₐ c₂' ∧ S.R c₁'' c₂')
        (fun c₁' c₁'' c₂' hb₁ hR' => by
          obtain ⟨c₂ₐ, c₂'', hrun, hb₂, hR''⟩ := S.barrier hR' hb₁
          exact ⟨c₂ₐ, hrun, .inr ⟨c₂'', hb₂⟩, c₂'', hb₂, hR''⟩)
        hp hR hb
    obtain ⟨cs₂'', hb₂, hR''⟩ := Forall₂.choose hF
    obtain ⟨logB, hB, hsubB⟩ := ih hR''
    exact ⟨logP ++ logB, .sync hp₂ hb₂ hB, hsubP.append hsubB⟩

theorem gridRun_sim {b m bs₁ log₁ m'} (h : GridRun L₁ b m bs₁ log₁ m') :
    ∀ {bs₂}, Smallstep.Forall₂ (Smallstep.Forall₂ S.R) bs₁ bs₂ →
      ∃ log₂, GridRun L₂ b m bs₂ log₂ m' ∧ LogSub log₂ log₁ := by
  induction h with
  | nil =>
    intro bs₂ hR
    cases hR
    exact ⟨[], .nil, by simp [LogSub]⟩
  | cons hb _ ih =>
    intro bs₂ hR
    cases hR with
    | cons hr hR =>
      obtain ⟨logB, hB, hsubB⟩ := blockRun_sim S hb hr
      obtain ⟨logG, hG, hsubG⟩ := ih hR
      exact ⟨logB ++ logG, .cons hB hG, hsubB.append hsubG⟩

end Lift

/-- Per-thread simulations lift to kernels.  Every thread makes the same
accesses in the same epochs, so race freedom carries over. -/
theorem kernelSeq_of_threadSim {L₁ L₂ : ThreadLang Loc Val} (S : ThreadSim L₁ L₂)
    {bs₁ : List (List L₁.Local)} {bs₂ : List (List L₂.Local)}
    (hR : Smallstep.Forall₂ (Smallstep.Forall₂ S.R) bs₁ bs₂) {m m' : Mem Loc Val}
    (h : KernelSeq L₁ bs₁ m m') : KernelSeq L₂ bs₂ m m' := by
  obtain ⟨log₁, hg, hrf⟩ := h
  obtain ⟨log₂, hg₂, hsub⟩ := gridRun_sim S hg hR
  exact ⟨log₂, hg₂, hrf.of_logSub hsub⟩

end SPMD

end
