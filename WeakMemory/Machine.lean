import WeakMemory.Language

/-! Thread and storage steps share a label. A run may interleave threads. -/

namespace WM

open Instr Mode

/-- A label records what a thread step tells the memory. -/
inductive Label where
  | R (x : Loc) (v : ℕ) (o : Mode)   -- read v from x
  | W (x : Loc) (v : ℕ) (o : Mode)   -- write v to x

/-- Thread state: the code that is left, and the registers. -/
structure TState where
  code : List Instr
  regs : Reg → ℕ

/-- Thread step. A load may read any value `v`;
    the memory step decides which `v` are possible.
    `Function.update f a b` is the function that sends `a` to `b` and every
    other `c` to `f c`: Mathlib's version of LoVe's `s[x ↦ n]`. -/
inductive TStep : TState → Label → TState → Prop where
  | load {r x o v rest regs} :
      TStep ⟨load r x o :: rest, regs⟩ (Label.R x v o)
            ⟨rest, Function.update regs r v⟩
  | store {x v o rest regs} :
      TStep ⟨store x v o :: rest, regs⟩ (Label.W x v o) ⟨rest, regs⟩

/-- System state, for any memory type `M`. -/
structure Sys (M : Type) where
  threads : List TState
  mem     : M

/-- System step. Either thread `i` takes a step and the memory accepts
    its label, or the memory takes a silent step on its own. -/
inductive SysStep {M : Type} (MStep : ℕ → M → Label → M → Prop)
    (MSilent : M → M → Prop) : Sys M → Sys M → Prop where
  | step {ts : List TState} {m m' : M} {t' : TState} {l : Label}
      (i : ℕ) (hi : i < ts.length)
      (ht : TStep ts[i] l t') (hm : MStep i m l m') :
      SysStep MStep MSilent ⟨ts, m⟩ ⟨ts.set i t', m'⟩
  | silent {ts : List TState} {m m' : M} (hm : MSilent m m') :
      SysStep MStep MSilent ⟨ts, m⟩ ⟨ts, m'⟩

def init {M : Type} (P : Program) (m₀ : M) : Sys M :=
  ⟨P.map (fun c => ⟨c, fun _ => 0⟩), m₀⟩

/-- The outcomes a machine allows for `P`: the final registers of complete
    runs, that is, runs from `init P m₀` that end with every thread's code empty. -/
def allowedOn {M : Type} (MStep : ℕ → M → Label → M → Prop) (MSilent : M → M → Prop)
    (m₀ : M) (P : Program) (o : Outcome) : Prop :=
  ∃ s, Relation.ReflTransGen (SysStep MStep MSilent) (init P m₀) s ∧
    (∀ t ∈ s.threads, t.code = []) ∧ s.threads.map (·.regs) = o

/-! SC memory: one value per location. -/

abbrev SCMem := Loc → ℕ

inductive SCStep : ℕ → SCMem → Label → SCMem → Prop where
  | read  {i m x v o} (h : m x = v) : SCStep i m (Label.R x v o) m
  | write {i m x v o} : SCStep i m (Label.W x v o) (Function.update m x v)

abbrev SCSys := SysStep SCStep (fun _ _ => False)

/-- The SC model: `Program → Outcome → Prop`, in the sense of Language.lean. -/
def SCAllowed : Program → Outcome → Prop :=
  allowedOn SCStep (fun _ _ => False) (fun _ => 0)

/-! TSO memory: a main memory and one store buffer per thread
    (newest write first). -/

structure TSOMem where
  mem : Loc → ℕ
  buf : ℕ → List (Loc × ℕ)

/-- Thread `i` reads its newest buffered write to `x`, else main memory.
    `l.find? f` is `some p` for the first `p` in `l` with `f p = true`, else `none`.
    `p.1 == x` is a `Bool` test (`find?` needs a `Bool`); `p.1`, `p.2` are the
    two parts of the pair `p`. -/
def TSOMem.lookup (M : TSOMem) (i : ℕ) (x : Loc) : ℕ :=
  match (M.buf i).find? (fun p => p.1 == x) with
  | some p => p.2
  | none   => M.mem x

-- `{ M with buf := b }` is `M` with its field `buf` replaced by `b`.
inductive TSOStep : ℕ → TSOMem → Label → TSOMem → Prop where
  | read  {i M x v o} (h : M.lookup i x = v) :
      TSOStep i M (Label.R x v o) M
  | write {i M x v o} :
      TSOStep i M (Label.W x v o)
        { M with buf := Function.update M.buf i ((x, v) :: M.buf i) }

/-- Silent step: the oldest write of some buffer reaches main memory. -/
inductive TSOFlush : TSOMem → TSOMem → Prop where
  | flush {M i x v rest} (h : M.buf i = rest ++ [(x, v)]) :
      TSOFlush M ⟨Function.update M.mem x v, Function.update M.buf i rest⟩

abbrev TSOSys := SysStep TSOStep TSOFlush

/-! An allowed outcome: build the run, one step at a time. -/

theorem mp_run : Relation.ReflTransGen SCSys
    (init (MP rel acq) (fun _ => 0))
    ⟨[⟨[], fun _ => 0⟩,
      ⟨[], Function.update (Function.update (fun _ => 0) "r1" 1) "r2" 42⟩],
     Function.update (Function.update (fun _ => 0) "data" 42) "flag" 1⟩ := by
  simp only [init, MP, List.map]
  refine .head (SysStep.step 0 (by simp) TStep.store SCStep.write) ?_
  refine .head (SysStep.step 0 (by simp) TStep.store SCStep.write) ?_
  refine .head (SysStep.step 1 (by simp) TStep.load (SCStep.read (v := 1) (by simp))) ?_
  refine .head (SysStep.step 1 (by simp) TStep.load (SCStep.read (v := 42) (by simp))) ?_
  exact .refl

/-- The run shows that SC allows this outcome of MP: the run, all code empty,
    and the registers match. -/
example : SCAllowed (MP rel acq)
    [fun _ => 0, Function.update (Function.update (fun _ => 0) "r1" 1) "r2" 42] :=
  ⟨_, mp_run, by simp, rfl⟩

/-- A fact that holds initially and survives a single step holds after a finite run. -/
theorem invariant {α : Type} {R : α → α → Prop} (P : α → Prop)
    (hstep : ∀ b c, P b → R b c → P c) {a b : α}
    (ha : P a) (hab : Relation.ReflTransGen R a b) : P b := by
  induction hab with
  | refl => exact ha
  | tail _ hbc ih => exact hstep _ _ ih hbc

end WM
