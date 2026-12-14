import WeakMemory.Graphs
import Mathlib.Order.WellFounded

/-! Tools for finite graphs and a checked ordering of the six store-buffering events. -/

namespace WM

open Relation

/-- Tool 1. If every edge goes forward in time, there is no cycle. -/
theorem acyclic_of_lt {E : Type} (r : E → E → Prop) (time : E → ℕ)
    (h : ∀ a b, r a b → time a < time b) : Acyclic r := by
  have key : ∀ a b, TransGen r a b → time a < time b := by
    intro a b hab
    induction hab with
    | single hab => exact h _ _ hab
    | tail _ hbc ih => exact lt_trans ih (h _ _ hbc)
  intro a haa
  exact lt_irrefl _ (key a a haa)

/-- Tool 2. If every edge makes the view grow, so does every path.
    `[Preorder β]`: `β` has a `≤` that is reflexive and transitive. The square
    brackets mean that Lean finds this `≤` by itself (instance search). -/
theorem le_of_transGen {E β : Type} [Preorder β] (r : E → E → Prop) (V : E → β)
    (h : ∀ a b, r a b → V a ≤ V b) :
    ∀ a b, TransGen r a b → V a ≤ V b := by
  intro a b hab
  induction hab with
  | single hab => exact h _ _ hab
  | tail _ hbc ih => exact le_trans ih (h _ _ hbc)

/-- Tool 3. A finite acyclic relation has an event with no incoming edge.
    Replaying a graph starts from such an event.
    `WellFounded r`: no infinite chain `… r a₂ a₁, r a₁ a₀`. Its consequence
    `has_min`: every nonempty set has an element with no `r`-predecessor in it.
    `Nonempty E`: there is at least one event to start from. -/
theorem exists_source {E : Type} [Finite E] [Nonempty E] (r : E → E → Prop)
    (h : Acyclic r) : ∃ a, ∀ b, ¬ r b a := by
  have : IsTrans E (TransGen r) := ⟨fun _ _ _ => TransGen.trans⟩
  have : Std.Irrefl (TransGen r) := ⟨h⟩
  have wf : WellFounded (TransGen r) := Finite.wellFounded_of_trans_of_irrefl _
  obtain ⟨a, -, ha⟩ := wf.has_min Set.univ Set.univ_nonempty
  exact ⟨a, fun b hb => ha b (Set.mem_univ b) (TransGen.single hb)⟩

/-! Proof by certificate. `Fin 6` is the type of the numbers 0, …, 5, and
    `e.val` is the same number as a `ℕ`. SB's events as `Fin 6`:
    0 = init x, 1 = init y, 2 = x := 1, 3 = r1 := y, 4 = y := 1, 5 = r2 := x.
    The weak SB graph as Bool tables. -/
def sbPo : Fin 6 → Fin 6 → Bool
  | 0, 2 | 0, 3 | 0, 4 | 0, 5 => true   -- the initial writes come first
  | 1, 2 | 1, 3 | 1, 4 | 1, 5 => true
  | 2, 3 | 4, 5 => true                 -- inside each thread
  | _, _ => false

def sbRf : Fin 6 → Fin 6 → Bool
  | 1, 3 | 0, 5 => true                 -- both reads read an initial 0
  | _, _ => false

def sbMo : Fin 6 → Fin 6 → Bool
  | 0, 2 | 1, 4 => true                 -- initial write, then the new write
  | _, _ => false

def sbEdge (a b : Fin 6) : Bool := sbPo a b || sbRf a b || sbMo a b

/-- The certificate: a time for each event. -/
def sbTime : Fin 6 → ℕ := fun e => e.val

theorem sb_edges_forward : ∀ a b, sbEdge a b = true → sbTime a < sbTime b := by
  decide

theorem sb_SRA_order : Acyclic (fun a b => sbEdge a b = true) :=
  acyclic_of_lt _ sbTime sb_edges_forward

end WM
