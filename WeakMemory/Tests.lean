import WeakMemory.Correspondence

/-! Store buffering and load buffering on the actual small-step machine. -/

namespace WM
open Instr Mode

def LB_test : Litmus :=
  ⟨LB, fun o => reg o 0 "r1" = 1 ∧ reg o 1 "r2" = 1⟩

/-- Both stores happen first. Neither thread has learned the other
thread's timestamp, so each can still read the initial message. -/
theorem sb_allowed : SB_test.AllowedBy ViewAllowed := by
  let oldX : Msg := ⟨"x", 0, 0, ⊥⟩
  let oldY : Msg := ⟨"y", 0, 0, ⊥⟩
  let s₁ := sendMessage start 0 "x" 1 .release
  let s₂ := sendMessage s₁ 1 "y" 1 .release
  let s₃ := receiveMessage s₂ 0 oldY .acquire
  let s₄ := receiveMessage s₃ 1 oldX .acquire
  have readY : VStep 0 s₂ (.R "y" 0 acq) s₃ := by
    apply receive_step s₂ 0 oldY .acquire
    · simp [oldY, s₂, s₁, sendMessage, start]
    · decide
  have readX : VStep 1 s₃ (.R "x" 0 acq) s₄ := by
    apply receive_step s₃ 1 oldX .acquire
    · simp [oldX, s₃, s₂, s₁, receiveMessage, sendMessage, start]
    · decide
  let a := Function.update (fun _ : Reg => 0) "r1" 0
  let b := Function.update (fun _ : Reg => 0) "r2" 0
  refine ⟨[a, b], ⟨⟨[⟨[], a⟩, ⟨[], b⟩], s₄⟩, ?_, by simp, rfl⟩, rfl, rfl⟩
  simp only [init, SB_test, SB, List.map]
  refine .head (SysStep.step 0 (by simp) TStep.store (send_step start 0 "x" 1 .release)) ?_
  refine .head (SysStep.step 1 (by simp) TStep.store (send_step s₁ 1 "y" 1 .release)) ?_
  refine .head (SysStep.step 0 (by simp) TStep.load readY) ?_
  refine .head (SysStep.step 1 (by simp) TStep.load readX) ?_
  exact .refl

namespace LoadBuffering

/-- The first load has to return 0. That thread has at most one
store left, so its register cannot change again. -/
inductive KeepsZero (r : Reg) : TState → Prop where
  | store {x v o} {regs : Reg → ℕ} (zero : regs r = 0) :
      KeepsZero r ⟨[Instr.store x v o], regs⟩
  | done {regs : Reg → ℕ} (zero : regs r = 0) : KeepsZero r ⟨[], regs⟩

theorem keeps {r : Reg} {a b : TState} {l : Label}
    (h : KeepsZero r a) (step : TStep a l b) : KeepsZero r b := by
  cases h with
  | store zero =>
    cases step
    exact .done zero
  | done _ => cases step

theorem zero {r : Reg} {a : TState} (h : KeepsZero r a) : a.regs r = 0 := by
  cases h with
  | store h => exact h
  | done h => exact h

inductive Safe : Sys VMem → Prop where
  | start : Safe (init LB WM.start)
  | left {a b m} (h : KeepsZero "r1" a) : Safe ⟨[a, b], m⟩
  | right {a b m} (h : KeepsZero "r2" b) : Safe ⟨[a, b], m⟩

theorem first {i : ℕ} {x : Loc} {o : Mode} {v : ℕ} {m : VMem}
    (read : VStep i start (.R x v o) m) : v = 0 := by
  cases read with
  | read msg hm hx ht =>
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hm
    rfl

theorem preserved (a b : Sys VMem) (h : Safe a)
    (step : SysStep VStep (fun _ _ => False) a b) : Safe b := by
  cases h with
  | start =>
    cases step with
    | silent impossible => cases impossible
    | step i hi thread memory =>
      have index : i = 0 ∨ i = 1 := by simp [LB] at hi; omega
      cases index with
      | inl h₀ =>
        subst i
        simp [LB] at thread
        cases thread
        apply Safe.left
        apply KeepsZero.store
        rw [Function.update_self]
        exact first memory
      | inr h₁ =>
        subst i
        simp [LB] at thread
        cases thread
        apply Safe.right
        apply KeepsZero.store
        rw [Function.update_self]
        exact first memory
  | left saved =>
    cases step with
    | silent impossible => cases impossible
    | step i hi thread memory =>
      have index : i = 0 ∨ i = 1 := by simp at hi; omega
      rcases index with rfl | rfl
      · exact .left (keeps saved thread)
      · exact .left saved
  | right saved =>
    cases step with
    | silent impossible => cases impossible
    | step i hi thread memory =>
      have index : i = 0 ∨ i = 1 := by simp at hi; omega
      rcases index with rfl | rfl
      · exact .right saved
      · exact .right (keeps saved thread)

end LoadBuffering

theorem lb_forbidden : ¬ LB_test.AllowedBy ViewAllowed := by
  intro h
  obtain ⟨o, ⟨s, run, finished, regs⟩, h₁, h₂⟩ := h
  subst o
  have safe := invariant LoadBuffering.Safe LoadBuffering.preserved .start run
  cases safe with
  | start => simp [init, LB] at finished
  | left saved => exact Nat.zero_ne_one ((LoadBuffering.zero saved).symm.trans h₁)
  | right saved => exact Nat.zero_ne_one ((LoadBuffering.zero saved).symm.trans h₂)

theorem sb_graph_allowed : SB_test.AllowedBy GraphAllowed :=
  (litmus_iff SB_test).mp sb_allowed

theorem lb_graph_forbidden : ¬ LB_test.AllowedBy GraphAllowed := by
  intro h
  exact lb_forbidden ((litmus_iff LB_test).mpr h)

end WM
