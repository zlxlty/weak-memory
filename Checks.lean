import WeakMemory

open WM

#check (staleData .release .acquire).AllowedBy ViewAllowed
#check (staleData .relaxed .acquire).AllowedBy ViewAllowed
#check (staleData .release .relaxed).AllowedBy ViewAllowed
#check (staleData .relaxed .relaxed).AllowedBy ViewAllowed
#check (staleData .release .acquire).WellFormed SCAllowed

#eval mpAfterFlag .rel .acq
#eval mpAfterFlag .rlx .acq
#eval mpAfterFlag .rel .rlx
#eval mpAfterFlag .rlx .rlx
#eval sbReads
#eval corr

#print axioms mp_run
#print axioms send_step
#print axioms receive_step
#print axioms relaxed_witness
#print axioms mp_relAcq_not_coherent
#print axioms sb_not_SC
#print axioms sb_SRA_order
#print axioms release_acquire_safe
#print axioms staleData_iff

-- Check both the statement and the dependencies of the general result.
#check WM.correspondence
#print axioms WM.soundness
#print axioms WM.completeness
#print axioms WM.correspondence
#print axioms WM.graph_staleData_iff
#print axioms WM.sb_allowed
#print axioms WM.lb_forbidden
#print axioms WM.sb_weak
#print axioms WM.mp_weak
#print axioms WM.lb_weak

-- The mixed cases catch a model that synchronizes on just one side.
example : ¬ (staleData .release .acquire).AllowedBy GraphAllowed := by
  rw [graph_staleData_iff]
  simp

example : (staleData .relaxed .acquire).AllowedBy GraphAllowed :=
  (graph_staleData_iff _ _).mpr (Or.inl rfl)

example : (staleData .release .relaxed).AllowedBy GraphAllowed :=
  (graph_staleData_iff _ _).mpr (Or.inr rfl)

example : (staleData .relaxed .relaxed).AllowedBy GraphAllowed :=
  (graph_staleData_iff _ _).mpr (Or.inl rfl)

example : SB_test.AllowedBy GraphAllowed := sb_graph_allowed
example : ¬ LB_test.AllowedBy GraphAllowed := lb_graph_forbidden
