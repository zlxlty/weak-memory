import WeakMemory.Views

/-! Restrict the flag modes and connect the example to the machine relation. -/

namespace WM

inductive ReadMode where
  | relaxed | acquire

inductive WriteMode where
  | relaxed | release

def readTag : ReadMode → Mode
  | .relaxed => .rlx
  | .acquire => .acq

def writeTag : WriteMode → Mode
  | .relaxed => .rlx
  | .release => .rel

def messagePassing (send : WriteMode) (receive : ReadMode) : Program :=
  MP (writeTag send) (readTag receive)

def staleData (send : WriteMode) (receive : ReadMode) : Litmus :=
  MP_test (writeTag send) (readTag receive)

example : (staleData .release .acquire).prog =
    messagePassing .release .acquire := rfl

/-- This instance starts with exactly x, y, data and flag. -/
def ViewAllowed : Model :=
  allowedOn VStep (fun _ _ => False) start

/-- The part of a writer's knowledge that goes into the new message. -/
def published (mode : WriteMode) (writer : View) (x : Loc) (t : Time) : View :=
  match mode with
  | .release => writer ⊔ View.single x t
  | .relaxed => View.single x t

/-- The reader always accounts for the message it actually read. -/
def afterRead (mode : ReadMode) (reader : View) (m : Msg) : View :=
  let seen := reader ⊔ View.single m.loc m.ts
  match mode with
  | .acquire => seen ⊔ m.view
  | .relaxed => seen

/-- One implementation of a write, with each intermediate value named. -/
def sendMessage (s : VMem) (i : ℕ) (x : Loc) (v : ℕ) (mode : WriteMode) : VMem :=
  let t := maxTs s.msgs x + 1
  let writer := s.views i
  let next := writer ⊔ View.single x t
  let m : Msg := ⟨x, v, t, published mode writer x t⟩
  ⟨s.msgs ++ [m], Function.update s.views i next⟩

theorem send_agrees (s : VMem) (i : ℕ) (x : Loc) (v : ℕ) (mode : WriteMode) :
    sendMessage s i x v mode = write s i x v (writeTag mode) := by
  cases mode <;> rfl

theorem send_step (s : VMem) (i : ℕ) (x : Loc) (v : ℕ) (mode : WriteMode) :
    VStep i s (.W x v (writeTag mode)) (sendMessage s i x v mode) := by
  rw [send_agrees]
  exact VStep.write rfl rfl

def receiveMessage (s : VMem) (i : ℕ) (m : Msg) (mode : ReadMode) : VMem :=
  ⟨s.msgs, Function.update s.views i (afterRead mode (s.views i) m)⟩

theorem receive_step (s : VMem) (i : ℕ) (m : Msg) (mode : ReadMode)
    (present : m ∈ s.msgs) (fresh : s.views i m.loc ≤ m.ts) :
    VStep i s (.R m.loc m.val (readTag mode)) (receiveMessage s i m mode) := by
  cases mode with
  | acquire => exact VStep.read m present rfl fresh
  | relaxed =>
    have h := VStep.read (i := i) (S := s) (x := m.loc) (o := .rlx) m present rfl fresh
    simpa [receiveMessage, afterRead, readTag] using h

/-- These are proofs about a particular computation. -/
example : mpAfterFlag .rel .acq = some [42] := by decide
example : mpAfterFlag .rlx .acq = some [0, 42] := by decide
example : mpAfterFlag .rel .rlx = some [0, 42] := by decide
example : mpAfterFlag .rlx .rlx = some [0, 42] := by decide

def sentData : VMem := sendMessage start 0 "data" 42 .relaxed

/-- The two writes happen first. A relaxed read ignores the incoming view.
An acquire read only learns what the flag message carries. -/
def flagMessage (send : WriteMode) : Msg :=
  ⟨"flag", 1, 1, published send (sentData.views 0) "flag" 1⟩

def oldData : Msg := ⟨"data", 0, 0, ⊥⟩

def sentFlag (send : WriteMode) := sendMessage sentData 0 "flag" 1 send

def sawFlag (send : WriteMode) (receive : ReadMode) :=
  receiveMessage (sentFlag send) 1 (flagMessage send) receive

theorem see_flag (send : WriteMode) (receive : ReadMode) :
    VStep 1 (sentFlag send) (.R "flag" 1 (readTag receive)) (sawFlag send receive) := by
  apply receive_step (sentFlag send) 1 (flagMessage send) receive
  · simp [sentFlag, sendMessage, flagMessage, sentData, maxTs, start]
  · cases send <;> decide

theorem see_old_data (send : WriteMode) (receive : ReadMode)
    (weak : send = .relaxed ∨ receive = .relaxed) :
    VStep 1 (sawFlag send receive) (.R "data" 0 .rlx)
      (receiveMessage (sawFlag send receive) 1 oldData .relaxed) := by
  apply receive_step (sawFlag send receive) 1 oldData .relaxed
  · simp [sawFlag, receiveMessage, sentFlag, sentData, sendMessage, oldData, start]
  · cases weak with
    | inl h => subst send; cases receive <;> decide
    | inr h => subst receive; cases send <;> decide

def readerRegs := Function.update (Function.update (fun _ : Reg => 0) "r1" 1) "r2" 0

theorem relaxed_witness (send : WriteMode) (receive : ReadMode)
    (weak : send = .relaxed ∨ receive = .relaxed) :
    (staleData send receive).AllowedBy ViewAllowed := by
  refine ⟨[fun _ => 0, readerRegs], ?_, rfl, rfl⟩
  refine ⟨⟨[⟨[], fun _ => 0⟩, ⟨[], readerRegs⟩],
    receiveMessage (sawFlag send receive) 1 oldData .relaxed⟩, ?_, by simp, rfl⟩
  simp only [init, staleData, MP_test, MP, List.map]
  refine .head (SysStep.step 0 (by simp) TStep.store (send_step start 0 "data" 42 .relaxed)) ?_
  refine .head (SysStep.step 0 (by simp) TStep.store (send_step sentData 0 "flag" 1 send)) ?_
  refine .head (SysStep.step 1 (by simp) TStep.load (see_flag send receive)) ?_
  refine .head (SysStep.step 1 (by simp) TStep.load (see_old_data send receive weak)) ?_
  exact .refl

end WM
