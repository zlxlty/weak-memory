import WeakMemory.MessagePassing

/-! Safety for every complete execution of the two-thread message-passing test.
The invariant separates the writer's history from the reader's knowledge. -/

namespace WM
open Instr Mode

namespace Safety

def publishedFlag := sentFlag .release

/-- Each position of the writer determines the history and the writer's view.
The reader never changes either of them. -/
inductive Writer : TState → List Msg → View → Prop where
  | initial : Writer
      ⟨[store "data" 42 rlx, store "flag" 1 rel], fun _ => 0⟩ start.msgs ⊥
  | data : Writer ⟨[store "flag" 1 rel], fun _ => 0⟩ sentData.msgs (sentData.views 0)
  | flag : Writer ⟨[], fun _ => 0⟩ publishedFlag.msgs (publishedFlag.views 0)

/-- Reading the new flag transfers the data timestamp. The next read then
has to return 42. If the reader sees the old flag, we make no claim. -/
inductive Reader : TState → View → Prop where
  | initial : Reader
      ⟨[load "r1" "flag" acq, load "r2" "data" rlx], fun _ => 0⟩ ⊥
  | flag {regs : Reg → ℕ} {v : View} (h : regs "r1" = 1 → 1 ≤ v "data") :
      Reader ⟨[load "r2" "data" rlx], regs⟩ v
  | done {regs : Reg → ℕ} {v : View} (h : regs "r1" = 1 → regs "r2" = 42) :
      Reader ⟨[], regs⟩ v

inductive Safe : Sys VMem → Prop where
  | pair {w r : TState} {s : VMem}
      (hw : Writer w s.msgs (s.views 0)) (hr : Reader r (s.views 1)) :
      Safe ⟨[w, r], s⟩

theorem flag_carries_data {w ms v m} (hw : Writer w ms v)
    (hm : m ∈ ms) (hx : m.loc = "flag") (hv : m.val = 1) : 1 ≤ m.view "data" := by
  cases hw
  · simp [start] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> contradiction
  · simp [sentData, sendMessage, start] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> contradiction
  · simp [publishedFlag, sentFlag, sentData, sendMessage, start] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> first | contradiction | decide

theorem fresh_data {w ms v m} (hw : Writer w ms v)
    (hm : m ∈ ms) (hx : m.loc = "data") (ht : 1 ≤ m.ts) : m.val = 42 := by
  cases hw
  · simp [start] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> contradiction
  · simp [sentData, sendMessage, start] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> first | contradiction | decide
  · simp [publishedFlag, sentFlag, sentData, sendMessage, start] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> first | contradiction | decide

theorem preserved (a b : Sys VMem) (ha : Safe a)
    (step : SysStep VStep (fun _ _ => False) a b) : Safe b := by
  cases ha with
  | @pair w r s hw hr =>
    cases step with
    | silent impossible => cases impossible
    | step i hi thread memory =>
      have index : i = 0 ∨ i = 1 := by simp at hi; omega
      cases index with
      | inl zero =>
        subst i
        change TStep w _ _ at thread
        generalize history : s.msgs = ms, view : s.views 0 = v at hw
        cases hw with
        | initial =>
          cases thread
          cases memory with
          | write ht hv =>
            subst_vars
            apply Safe.pair
            · simp only [Function.update_self, history, view]
              exact Writer.data
            · simpa using hr
        | data =>
          cases thread
          cases memory with
          | write ht hv =>
            subst_vars
            apply Safe.pair
            · simp only [Function.update_self, history, view]
              exact Writer.flag
            · simpa using hr
        | flag => cases thread
      | inr one =>
        subst i
        change TStep r _ _ at thread
        generalize view : s.views 1 = v at hr
        cases hr with
        | initial =>
          cases thread
          cases memory with
          | read m hm hx ht =>
            apply Safe.pair
            · simpa using hw
            · apply Reader.flag
              simp only [Function.update_self, if_true, Pi.sup_apply]
              intro hv
              exact le_trans (flag_carries_data hw hm hx hv) le_sup_right
        | flag learned =>
          cases thread
          cases memory with
          | read m hm hx ht =>
            apply Safe.pair
            · simpa using hw
            · apply Reader.done
              simp only [Function.update_self, Function.update_of_ne (by decide : "r1" ≠ "r2")]
              intro hv
              exact fresh_data hw hm hx (le_trans (learned hv) (view ▸ ht))
        | done => cases thread

end Safety

open Safety

theorem release_acquire_safe : ¬ (staleData .release .acquire).AllowedBy ViewAllowed := by
  intro bad
  obtain ⟨o, ⟨s, run, finished, regs⟩, flag, old⟩ := bad
  have safe := invariant Safe preserved (.pair .initial .initial) run
  subst o
  cases safe with
  | @pair w r mem hw hr =>
    generalize mem.views 1 = v at hr
    cases hr with
    | initial => simp at finished
    | flag _ => simp at finished
    | done h =>
      have actual := h flag
      exact (by decide : (42 : ℕ) ≠ 0) (actual.symm.trans old)

/-- The weak outcome is possible exactly when either flag operation is relaxed. -/
theorem staleData_iff (send : WriteMode) (receive : ReadMode) :
    (staleData send receive).AllowedBy ViewAllowed ↔
      send = .relaxed ∨ receive = .relaxed := by
  constructor
  · intro allowed
    cases send with
    | relaxed => exact Or.inl rfl
    | release =>
      cases receive with
      | relaxed => exact Or.inr rfl
      | acquire => exact False.elim (release_acquire_safe allowed)
  · exact relaxed_witness send receive

end WM
