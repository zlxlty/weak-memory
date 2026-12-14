import WeakMemory.Record
import WeakMemory.Replay
import WeakMemory.Safety

namespace WM

/-- The two models allow exactly the same final register files.
The graph includes an ordering of the events witnessing SRA order. -/
theorem correspondence (P : Program) (o : Outcome) :
    ViewAllowed P o ↔ GraphAllowed P o := by
  constructor
  · exact soundness P o
  · exact completeness P o

/-- We can now transfer any litmus test between the two models. -/
theorem litmus_iff (test : Litmus) :
    test.AllowedBy ViewAllowed ↔ test.AllowedBy GraphAllowed := by
  constructor
  · intro h
    obtain ⟨o, run, cond⟩ := h
    exact ⟨o, soundness test.prog o run, cond⟩
  · intro h
    obtain ⟨o, graph, cond⟩ := h
    exact ⟨o, completeness test.prog o graph, cond⟩

theorem graph_staleData_iff (send : WriteMode) (receive : ReadMode) :
    (staleData send receive).AllowedBy GraphAllowed ↔
      send = .relaxed ∨ receive = .relaxed := by
  rw [← litmus_iff]
  exact staleData_iff send receive

end WM
