import WeakMemory.History

/-! Completeness. Fix a consistent graph and replay its proposed order.
We explain each nonzero entry of a view by an event in the graph. -/

namespace WM
namespace Replay

variable {all es : List Event} {a b : Event} {u v : View}

/-- The timestamp at x comes from b itself or from an event before b. -/
def Explained (all : List Event) (b : Event) (v : View) : Prop :=
  ∀ x, v x = 0 ∨ ∃ a ∈ all, a.loc = x ∧ v x ≤ a.ts ∧ (a = b ∨ (execution all).hb a b)

theorem zero : Explained all b ⊥ := by
  intro x
  exact Or.inl rfl

theorem single (hb : b ∈ all) : Explained all b (View.single b.loc b.ts) := by
  intro x
  by_cases eq : x = b.loc
  · subst x
    right
    exact ⟨b, hb, rfl, by simp [View.single], Or.inl rfl⟩
  · left
    simp [View.single, eq]

theorem join (hu : Explained all b u) (hv : Explained all b v) :
    Explained all b (u ⊔ v) := by
  intro x
  have at_x : (u ⊔ v) x = max (u x) (v x) := rfl
  cases Nat.le_total (u x) (v x) with
  | inl h =>
    rw [at_x, Nat.max_eq_right h]
    exact hv x
  | inr h =>
    rw [at_x, Nat.max_eq_left h]
    exact hu x

theorem carry (ha : Explained all a v) (path : (execution all).hb a b) :
    Explained all b v := by
  intro x
  rcases ha x with h | ⟨c, hc, loc, le, before⟩
  · exact Or.inl h
  · refine Or.inr ⟨c, hc, loc, le, Or.inr ?_⟩
    cases before with
    | inl eq => rw [eq]; exact path
    | inr earlier => exact earlier.trans path

/-- If the view required a newer write, the read would violate coherence. -/
theorem fresh {P : Program} {ts : List TState} {w r : Event}
    (h : Candidate P all ts) (coh : (execution all).Coherent)
    (edge : (execution all).rf w r) (seen : Explained all r v) :
    v w.loc ≤ w.ts := by
  rcases seen w.loc with h₀ | ⟨a, ha, same, le, before⟩
  · rw [h₀]; exact Nat.zero_le _
  · cases before with
    | inl eq =>
      obtain ⟨_, _, _, _, _, _, stamp, _⟩ := edge
      rw [eq, ← stamp] at le
      exact le
    | inr path => exact le_trans le (read_bound h coh edge ha same path)

/-- We have replayed the prefix es. For each thread
we keep a fact about its next instruction, whatever that instruction is. -/
def Ready (all es : List Event) (views : ℕ → View) : Prop :=
  ∀ b ∈ all, es.length < b.pos → Explained all b (views b.tid)

theorem advance {views : ℕ → View} (ready : Ready all es views)
    {i : ℕ} {l : Label} {t : Time} (ha : nextEvent es i l t ∈ all)
    (seen : Explained all (nextEvent es i l t) v) :
    Ready all (nextEvent es i l t :: es) (Function.update views i v) := by
  intro b hb later
  by_cases same : b.tid = i
  · rw [same, Function.update_self]
    have po : (execution all).po (nextEvent es i l t) b :=
      ⟨ha, hb, later, Or.inr same.symm⟩
    exact carry seen (.single (Or.inl po))
  · rw [Function.update_of_ne same]
    exact ready b hb (Nat.lt_trans (Nat.lt_succ_self _) later)

/-- Each write in the prefix has a message. An acquire load that
reads it can account for every timestamp in the message. -/
def Stored (all es : List Event) (msgs : List Msg) : Prop :=
  ∀ w ∈ es, w.isWrite → ∃ m ∈ msgs, Matches w m ∧
    ∀ r, (execution all).rf w r → r.acquire → Explained all r m.view

theorem stored_start : Stored all initialEvents start.msgs := by
  intro w hw _
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
  refine ⟨⟨x, 0, 0, ⊥⟩, List.mem_map.mpr ⟨x, hx, rfl⟩, ⟨trivial, rfl, rfl, rfl⟩, ?_⟩
  intro r _ _
  exact zero

theorem store {msgs : List Msg} (old : Stored all es msgs)
    {i : ℕ} {x : Loc} {val : ℕ} {o : Mode} {t : Time}
    (seen : Explained all (nextEvent es i (.W x val o) t) v) :
    Stored all (nextEvent es i (.W x val o) t :: es)
      (msgs ++ [⟨x, val, t, if o = .rel then v else View.single x t⟩]) := by
  intro w hw write
  rcases List.mem_cons.mp hw with rfl | hw
  · refine ⟨_, List.mem_append.mpr (Or.inr List.mem_cons_self),
       ⟨trivial, rfl, rfl, rfl⟩, ?_⟩
    intro r edge acq
    by_cases rel : o = .rel
    · rw [if_pos rel]
      exact carry seen (.single (Or.inr ⟨rel, edge, acq⟩))
    · rw [if_neg rel]
      obtain ⟨_, hr, _, _, _, loc, time, _⟩ := edge
      change x = r.loc at loc
      change t = r.ts at time
      rw [loc, time]
      exact single hr
  · obtain ⟨m, hm, matches', h⟩ := old w hw write
    exact ⟨m, List.mem_append.mpr (Or.inl hm), matches', h⟩

/-- Induct on the prefix. The whole graph stays fixed, so we can use
its coherence at every load. The thread steps come from the candidate. -/
theorem replay {P : Program} {final ts : List TState}
    (whole : Candidate P all final) (coh : (execution all).Coherent)
    (part : Candidate P es ts) (sub : es ⊆ all) :
    ∃ s : VMem, Relation.ReflTransGen (SysStep VStep (fun _ _ => False))
      (init P start) ⟨ts, s⟩ ∧ Counts es s ∧ Ready all es s.views ∧ Stored all es s.msgs := by
  induction part with
  | start =>
    refine ⟨start, .refl, counts_start, ?_, stored_start⟩
    intro b _ _
    exact zero
  | @store es ts i t' x val o prev hi ht ih =>
    obtain ⟨s, run, count, ready, stored⟩ :=
      ih (fun _ he => sub (List.mem_cons_of_mem _ he))
    let t := countWrites es x + 1
    let e := nextEvent es i (.W x val o) t
    have he : e ∈ all := sub List.mem_cons_self
    have seen : Explained all e (s.views i ⊔ View.single x t) :=
      join (ready e he (Nat.lt_succ_self _)) (single he)
    refine ⟨write s i x val o, run.tail (SysStep.step i hi ht (VStep.write rfl rfl)),
      counts_write count i x val o, ?_, ?_⟩
    · simp only [write, count x]
      exact advance ready he seen
    · simp only [write, count x]
      exact store stored seen
  | @load es ts i t' x val o w prev hi ht hw write hx hv ih =>
    obtain ⟨s, run, count, ready, stored⟩ :=
      ih (fun _ he => sub (List.mem_cons_of_mem _ he))
    let r := nextEvent es i (.R x val o) w.ts
    have hr : r ∈ all := sub List.mem_cons_self
    have edge : (execution all).rf w r :=
      ⟨sub (List.mem_cons_of_mem _ hw), hr, prev.before hw, write, id, hx, rfl, hv⟩
    obtain ⟨m, hm, ⟨_, loc, value, time⟩, explains⟩ := stored w hw write
    have prior : Explained all r (s.views i) := ready r hr (Nat.lt_succ_self _)
    have bound : s.views i x ≤ m.ts := by
      rw [← hx, ← time]
      exact fresh whole coh edge prior
    let seen := s.views i ⊔ View.single x m.ts ⊔ (if o = .acq then m.view else ⊥)
    have learn : Explained all r seen := by
      apply join
      · apply join prior
        rw [← time]
        exact single hr
      · by_cases acq : o = .acq
        · rw [if_pos acq]
          exact explains r edge acq
        · rw [if_neg acq]
          exact zero
    let next : VMem := ⟨s.msgs, Function.update s.views i seen⟩
    have mem : VStep i s (.R x val o) next := by
      rw [← hv, value]
      exact VStep.read m hm (loc.symm.trans hx) bound
    refine ⟨next, run.tail (SysStep.step i hi ht mem), count, advance ready hr learn, ?_⟩
    intro a ha wa
    rcases List.mem_cons.mp ha with rfl | ha
    · cases wa
    · exact stored a ha wa

end Replay

theorem completeness (P : Program) (o : Outcome) :
    GraphAllowed P o → ViewAllowed P o := by
  intro h
  obtain ⟨es, ts, candidate, consistent, done, regs⟩ := h
  obtain ⟨s, run, _⟩ := Replay.replay candidate consistent.1 candidate (fun _ ha => ha)
  exact ⟨⟨ts, s⟩, run, done, regs⟩

end WM
