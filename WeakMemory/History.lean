import WeakMemory.Execution

/-! Facts used in both directions. A write is identified by its location
and its number there. In the machine that number is the timestamp. -/

namespace WM

variable {P : Program} {es : List Event} {ts : List TState}

theorem Candidate.unique_write (h : Candidate P es ts) {a b : Event}
    (ha : a ∈ es) (hb : b ∈ es) (wa : a.isWrite) (wb : b.isWrite)
    (loc : a.loc = b.loc) (time : a.ts = b.ts) : a = b := by
  induction h with
  | start =>
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
    change x = y at loc
    rw [loc]
  | store prev hi ht ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · rcases List.mem_cons.mp hb with rfl | hb
      · rfl
      · have bound := (prev.bounds b hb).2
        rw [← loc, ← time] at bound
        exact False.elim (Nat.not_succ_le_self _ bound)
    · rcases List.mem_cons.mp hb with rfl | hb
      · have bound := (prev.bounds a ha).2
        rw [loc, time] at bound
        exact False.elim (Nat.not_succ_le_self _ bound)
      · exact ih ha hb
  | load prev hi ht hw write hx hv ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · cases wa
    rcases List.mem_cons.mp hb with rfl | hb
    · cases wb
    exact ih ha hb

def Matches (w : Event) (m : Msg) : Prop :=
  w.isWrite ∧ w.loc = m.loc ∧ w.val = m.val ∧ w.ts = m.ts

def Counts (es : List Event) (s : VMem) : Prop :=
  ∀ x, maxTs s.msgs x = countWrites es x

theorem counts_start : Counts initialEvents start := by
  intro x
  have zero : ∀ ms : List Msg, (∀ m ∈ ms, m.ts = 0) →
      ms.foldl (fun t m => max t m.ts) 0 = 0 := by
    intro ms
    induction ms with
    | nil => intro _; rfl
    | cons m ms ih =>
      intro h
      rw [List.foldl_cons, h m List.mem_cons_self]
      exact ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
  change maxTs start.msgs x = 0
  apply zero
  intro m hm
  obtain ⟨hm, _⟩ := List.mem_filter.mp hm
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hm
  rfl

theorem counts_write {s : VMem} (h : Counts es s) (i : ℕ) (x : Loc) (v : ℕ) (o : Mode) :
    Counts (nextEvent es i (.W x v o) (countWrites es x + 1) :: es)
      (write s i x v o) := by
  intro y
  by_cases same : x = y
  · subst y
    simp [write, maxTs, List.filter_append, List.foldl_append, nextEvent, countWrites]
    exact h x
  · simp [write, maxTs, List.filter_append, nextEvent, countWrites, same]
    exact h y

/-- Every happens-before edge goes from an earlier position to a later one. -/
theorem hb_forward {a b : Event} (path : (execution es).hb a b) :
    a ∈ es ∧ b ∈ es ∧ a.pos < b.pos := by
  induction path with
  | single edge =>
    cases edge with
    | inl po => exact ⟨po.1, po.2.1, po.2.2.1⟩
    | inr sw =>
      have rf := sw.2.1
      exact ⟨rf.1, rf.2.1, rf.2.2.1⟩
  | tail _ edge ih =>
    cases edge with
    | inl po => exact ⟨ih.1, po.2.1, lt_trans ih.2.2 po.2.2.1⟩
    | inr sw =>
      have rf := sw.2.1
      exact ⟨ih.1, rf.2.1, lt_trans ih.2.2 rf.2.2.1⟩

/-- An eco path stays at one location. If the timestamp does not increase,
the only possible edges are reads-from edges, which go forward in position. -/
def Later (a b : Event) : Prop :=
  a.loc = b.loc ∧ (a.ts < b.ts ∨ (a.ts = b.ts ∧ a.pos < b.pos))

theorem eco_edge {a b : Event}
    (e : ((execution es).rf ⊔ (execution es).mo ⊔ (execution es).fr) a b) :
    Later a b := by
  rcases e with (rf | mo) | fr
  · obtain ⟨_, _, hpos, _, _, hx, ht, _⟩ := rf
    exact ⟨hx, Or.inr ⟨ht, hpos⟩⟩
  · obtain ⟨_, _, _, _, hx, ht⟩ := mo
    exact ⟨hx, Or.inl ht⟩
  · obtain ⟨w, ⟨_, _, _, _, _, hx, ht, _⟩, ⟨_, _, _, _, hy, hs⟩⟩ := fr
    exact ⟨hx.symm.trans hy, Or.inl (ht ▸ hs)⟩

theorem eco_later {a b : Event} (path : (execution es).eco a b) : Later a b := by
  induction path with
  | single edge => exact eco_edge edge
  | tail _ edge ih =>
    obtain ⟨hx, h₁⟩ := ih
    obtain ⟨hy, h₂⟩ := eco_edge edge
    refine ⟨hx.trans hy, ?_⟩
    rcases h₁ with lt | ⟨eq, pos⟩
    · rcases h₂ with lt' | ⟨eq', _⟩
      · exact Or.inl (lt_trans lt lt')
      · exact Or.inl (eq' ▸ lt)
    · rcases h₂ with lt' | ⟨eq', pos'⟩
      · exact Or.inl (eq ▸ lt')
      · exact Or.inr ⟨eq.trans eq', lt_trans pos pos'⟩

end WM
