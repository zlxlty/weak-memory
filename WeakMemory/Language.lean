import Mathlib.Logic.Relation
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Logic.Function.Basic

/-! Straight-line programs and predicates on final registers. -/

namespace WM

/-- Access modes: three tags for the load and store fragment. -/
inductive Mode where
  | rlx | acq | rel
  deriving DecidableEq, Repr
-- deriving DecidableEq: Lean can decide `o = rel`, so `if o = rel then …` works.
-- deriving Repr: `#eval` can print values of this type.

-- abbrev: a name that Lean always unfolds, so `Loc` is exactly `String`.
abbrev Loc := String   -- shared locations: "x", "y", "data", "flag"
abbrev Reg := String   -- registers, local to one thread: "r1", "r2"

inductive Instr where
  | load  (r : Reg) (x : Loc) (o : Mode)   -- r := x.load(o)
  | store (x : Loc) (v : ℕ) (o : Mode)     -- x.store(v, o)
  deriving Repr

abbrev Thread  := List Instr
abbrev Program := List Thread              -- thread 0, thread 1, ...

open Instr Mode   -- lets us write `store`, `load`, `rel` instead of `Instr.store`, …

/-- Store buffering. Weak outcome: r1 = 0 and r2 = 0. -/
def SB : Program :=
  [ [store "x" 1 rel, load "r1" "y" acq],
    [store "y" 1 rel, load "r2" "x" acq] ]

/-- Message passing. `wmode` is the mode of the flag write and
    `rmode` the mode of the flag read. Weak outcome: r1 = 1 and r2 = 0. -/
def MP (wmode rmode : Mode) : Program :=
  [ [store "data" 42 rlx, store "flag" 1 wmode],
    [load "r1" "flag" rmode, load "r2" "data" rlx] ]

/-- Load buffering. Weak outcome: r1 = 1 and r2 = 1. -/
def LB : Program :=
  [ [load "r1" "x" rlx, store "y" 1 rlx],
    [load "r2" "y" rlx, store "x" 1 rlx] ]

/-- An outcome: the final registers of each thread, in thread order. -/
abbrev Outcome := List (Reg → ℕ)

/-- Register `r` of thread `i` in outcome `o` (0 if there is no thread `i`).
    `o.getD i d` is the `i`-th element of the list `o`, or `d` if `o` is too short. -/
def reg (o : Outcome) (i : ℕ) (r : Reg) : ℕ := (o.getD i (fun _ => 0)) r

/-- A memory model, seen from outside: for each program, the outcomes it allows.
    A relation can allow more than one outcome for the same program. -/
abbrev Model := Program → Outcome → Prop

/-- An outcome of `P` is weak if SC does not allow it. -/
def Weak (SC : Model) (P : Program) (o : Outcome) : Prop := ¬ SC P o

/-- A litmus test: a program and a condition on its outcomes. -/
structure Litmus where
  prog : Program
  cond : Outcome → Prop

/-- Well-formed: every outcome that meets the condition is weak. -/
def Litmus.WellFormed (SC : Model) (t : Litmus) : Prop :=
  ∀ o, t.cond o → Weak SC t.prog o

/-- The question a test asks about a model `M`. -/
def Litmus.AllowedBy (M : Model) (t : Litmus) : Prop :=
  ∃ o, M t.prog o ∧ t.cond o

def SB_test : Litmus :=
  ⟨SB, fun o => reg o 0 "r1" = 0 ∧ reg o 1 "r2" = 0⟩

def MP_test (wmode rmode : Mode) : Litmus :=
  ⟨MP wmode rmode, fun o => reg o 1 "r1" = 1 ∧ reg o 1 "r2" = 0⟩

/-- A sanity check: a model that allows every outcome allows SB. -/
example : SB_test.AllowedBy (fun _ _ => True) :=
  ⟨[fun _ => 0, fun _ => 0], trivial, rfl, rfl⟩

end WM
