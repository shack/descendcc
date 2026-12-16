module

public import DescendCC.Thread

/-!
# Kernels: sequential and interleaving semantics

A kernel launch runs the threads of a grid of blocks over one memory.

* `KernelSeq` is the sequential, thread-major semantics: block after block,
  and inside a block thread after thread up to the next barrier.  It is
  defined only if the run terminates, has no barrier divergence and no data
  race; otherwise the launch is undefined behaviour.  This is the semantics
  both Descend and the emitted CUDA subset are given.
* `PStep` is the interleaving semantics: any thread of any block may step
  next, and a block passes a barrier when all of its threads wait there.  This
  is the model of the GPU.
* `schedule_independence` (in `DescendCC.ScheduleIndependence`) connects the
  two, once and for all thread languages.
-/

@[expose] public section

namespace SPMD

open Smallstep

variable {Loc Val : Type} [DecidableEq Loc] (L : ThreadLang Loc Val)

/-! ## Data races -/

/-- One access in the log of a sequential run, with the thread that made it
and the number of barriers its block had passed. -/
structure Entry (Loc Val : Type) where
  blk : Nat
  thr : Nat
  epoch : Nat
  acc : Access Loc Val

/-- A data race: two different threads touch the same location, at least one of
them writes, and no barrier orders them.  Blocks never synchronise with each
other inside a kernel, so accesses from different blocks are never ordered. -/
def Conflict (e₁ e₂ : Entry Loc Val) : Prop :=
  (e₁.blk ≠ e₂.blk ∨ (e₁.thr ≠ e₂.thr ∧ e₁.epoch = e₂.epoch)) ∧
  (∃ l, e₁.acc.loc? = some l ∧ e₂.acc.loc? = some l) ∧
  (e₁.acc.isWrite = true ∨ e₂.acc.isWrite = true)

def RaceFree (log : List (Entry Loc Val)) : Prop :=
  ∀ e₁ ∈ log, ∀ e₂ ∈ log, ¬ Conflict e₁ e₂

/-! ## Sequential, thread-major semantics -/

/-- Thread `t` of block `b` in epoch `k` runs alone from `c` until it waits at
a barrier or is done. -/
inductive Segment (b t k : Nat) :
    Mem Loc Val → L.Local → List (Entry Loc Val) → Mem Loc Val → L.Local → Prop
  | stop {m c} : (L.done c ∨ ∃ c', L.barrier c c') → Segment b t k m c [] m c
  | step {m c a c₁ log m' c'} : L.step c a c₁ → Access.Allowed m a →
      Segment b t k (Access.apply m a) c₁ log m' c' →
      Segment b t k m c (⟨b, t, k, a⟩ :: log) m' c'

/-- In epoch `k`, threads `t, t+1, …` of block `b` run their segments in order. -/
inductive Phase (b k : Nat) :
    Nat → Mem Loc Val → List L.Local → List (Entry Loc Val) → Mem Loc Val → List L.Local → Prop
  | nil {t m} : Phase b k t m [] [] m []
  | cons {t m c cs log₁ m₁ c' log₂ m₂ cs'} :
      Segment L b t k m c log₁ m₁ c' → Phase b k (t + 1) m₁ cs log₂ m₂ cs' →
      Phase b k t m (c :: cs) (log₁ ++ log₂) m₂ (c' :: cs')

/-- Block `b` runs to completion from epoch `k`, phase after phase.  If its
threads disagree on whether to wait or to finish (barrier divergence), no rule
applies and the run is undefined. -/
inductive BlockRun (b : Nat) :
    Nat → Mem Loc Val → List L.Local → List (Entry Loc Val) → Mem Loc Val → Prop
  | finish {k m cs log m' cs'} : Phase L b k 0 m cs log m' cs' → (∀ c ∈ cs', L.done c) →
      BlockRun b k m cs log m'
  | sync {k m cs log₁ m₁ cs' cs'' log₂ m₂} : Phase L b k 0 m cs log₁ m₁ cs' →
      Smallstep.Forall₂ L.barrier cs' cs'' → BlockRun b (k + 1) m₁ cs'' log₂ m₂ →
      BlockRun b k m cs (log₁ ++ log₂) m₂

/-- Blocks `b, b+1, …` run one after the other. -/
inductive GridRun :
    Nat → Mem Loc Val → List (List L.Local) → List (Entry Loc Val) → Mem Loc Val → Prop
  | nil {b m} : GridRun b m [] [] m
  | cons {b m cs bs log₁ m₁ log₂ m₂} : BlockRun L b 0 m cs log₁ m₁ →
      GridRun (b + 1) m₁ bs log₂ m₂ → GridRun b m (cs :: bs) (log₁ ++ log₂) m₂

/-- A kernel launch with initial thread states `bs` (one list per block) turns
`m` into `m'`.  Not defined if the run races, deadlocks, gets stuck or diverges:
then the launch is undefined behaviour. -/
def KernelSeq (bs : List (List L.Local)) (m m' : Mem Loc Val) : Prop :=
  ∃ log, GridRun L 0 m bs log m' ∧ RaceFree log

/-! ## Interleaving semantics -/

structure PState where
  mem : Mem Loc Val
  blocks : List (List L.Local)

/-- Any thread of any block may step next; a block with at least one thread
passes a barrier when all of its threads wait there. -/
inductive PStep : PState L → PState L → Prop
  | thread {m bs b cs t c a c'} : bs[b]? = some cs → cs[t]? = some c →
      L.step c a c' → Access.Allowed m a →
      PStep ⟨m, bs⟩ ⟨Access.apply m a, bs.set b (cs.set t c')⟩
  | barrier {m bs b cs cs'} : bs[b]? = some cs → cs ≠ [] →
      Smallstep.Forall₂ L.barrier cs cs' →
      PStep ⟨m, bs⟩ ⟨m, bs.set b cs'⟩

def PFinal (s : PState L) : Prop :=
  ∀ cs ∈ s.blocks, ∀ c ∈ cs, L.done c

/-- `n` steps of `r`. -/
inductive StepsN {α : Type} (r : α → α → Prop) : Nat → α → α → Prop
  | zero {a} : StepsN r 0 a a
  | succ {n a b c} : r a b → StepsN r n b c → StepsN r (n + 1) a c

end SPMD

end
