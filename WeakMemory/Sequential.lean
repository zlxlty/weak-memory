import WeakMemory.Tests

/-! To see that all three conditions really are weak outcomes, check
every interleaving under SC. There are just two choices at each step. -/

namespace WM
namespace Sequential

/-- One SC instruction. Only used when this thread has code left. -/
def next (a : TState) (m : SCMem) : TState × SCMem :=
  match a.code with
  | [] => (a, m)
  | .load r x _ :: rest => (⟨rest, Function.update a.regs r (m x)⟩, m)
  | .store x v _ :: rest => (⟨rest, a.regs⟩, Function.update m x v)

/-- The two small-step rules determine the result used by next. -/
theorem next_eq {i : ℕ} {a b : TState} {m m' : SCMem} {l : Label}
    (thread : TStep a l b) (mem : SCStep i m l m') :
    a.code.isEmpty = false ∧ next a m = (b, m') := by
  cases thread with
  | load =>
    cases mem with
    | read h =>
      rw [← h]
      exact ⟨rfl, rfl⟩
  | store =>
    cases mem
    exact ⟨rfl, rfl⟩

def finishedSafe (bad : Outcome → Bool) (a b : TState) : Bool :=
  a.code.isEmpty && b.code.isEmpty && !bad [a.regs, b.regs]

/-- Running out of fuel before both threads finish counts as a failure.
Otherwise we must pass the test for every possible choice of thread. -/
def check (bad : Outcome → Bool) : ℕ → TState → TState → SCMem → Bool
  | 0, a, b, _ => finishedSafe bad a b
  | n + 1, a, b, m =>
    if a.code.isEmpty && b.code.isEmpty then finishedSafe bad a b
    else
      (a.code.isEmpty || check bad n (next a m).1 b (next a m).2) &&
      (b.code.isEmpty || check bad n a (next b m).1 (next b m).2)

theorem correct (bad : Outcome → Bool) (n : ℕ) (a b : TState) (m : SCMem)
    (ok : check bad n a b m = true) (s : Sys SCMem)
    (run : Relation.ReflTransGen SCSys ⟨[a, b], m⟩ s)
    (done : ∀ t ∈ s.threads, t.code = []) :
    bad (s.threads.map (·.regs)) = false := by
  induction n generalizing a b m with
  | zero =>
    simp [check, finishedSafe] at ok
    rcases run.cases_head with eq | ⟨c, step, _⟩
    · subst s
      exact ok.2
    · cases step with
      | silent impossible => cases impossible
      | step i hi thread mem =>
        have index : i = 0 ∨ i = 1 := by simp at hi; omega
        have nonempty := (next_eq thread mem).1
        rcases index with rfl | rfl
        · simp [ok.1.1] at nonempty
        · simp [ok.1.2] at nonempty
  | succ n ih =>
    rcases run.cases_head with eq | ⟨c, step, tail⟩
    · subst s
      have ha := done a (by simp)
      have hb := done b (by simp)
      simpa [check, finishedSafe, ha, hb] using ok
    · cases step with
      | silent impossible => cases impossible
      | @step ts m₀ m' t' l i hi thread mem =>
        have index : i = 0 ∨ i = 1 := by simp at hi; omega
        rcases index with rfl | rfl
        · change TStep a l t' at thread
          obtain ⟨active, eq⟩ := next_eq thread mem
          simp [check, active, eq] at ok
          exact ih t' b m' ok.1 tail
        · change TStep b l t' at thread
          obtain ⟨active, eq⟩ := next_eq thread mem
          simp [check, active, eq] at ok
          exact ih a t' m' ok.2 tail

/-- Apply the checker to the initial state. Only the forward implication
from a successful check is needed. -/
theorem weak (a b : Thread) (bad : Outcome → Bool) (n : ℕ)
    (ok : check bad n ⟨a, fun _ => 0⟩ ⟨b, fun _ => 0⟩ (fun _ => 0) = true)
    (o : Outcome) (hit : bad o = true) : Weak SCAllowed [a, b] o := by
  intro allowed
  obtain ⟨s, run, done, regs⟩ := allowed
  have safe := correct bad n _ _ _ ok s run done
  rw [regs, hit] at safe
  cases safe

end Sequential

theorem sb_weak : SB_test.WellFormed SCAllowed := by
  intro o h
  let bad := fun out => reg out 0 "r1" == 0 && reg out 1 "r2" == 0
  refine Sequential.weak _ _ bad 4 ?_ o ?_
  · rfl
  · simp [bad, h.1, h.2]

theorem lb_weak : LB_test.WellFormed SCAllowed := by
  intro o h
  let bad := fun out => reg out 0 "r1" == 1 && reg out 1 "r2" == 1
  refine Sequential.weak _ _ bad 4 ?_ o ?_
  · rfl
  · simp [bad, h.1, h.2]

theorem mp_weak (w r : Mode) : (MP_test w r).WellFormed SCAllowed := by
  intro o h
  let bad := fun out => reg out 1 "r1" == 1 && reg out 1 "r2" == 0
  refine Sequential.weak _ _ bad 4 ?_ o ?_
  · rfl
  · simp [bad, h.1, h.2]

end WM
