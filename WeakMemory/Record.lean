import WeakMemory.History

/-! For soundness, remember the view just after each step of a run.
The graph itself mentions no views. These notes help us prove coherence. -/

namespace WM
namespace Record

variable {P : Program} {es : List Event} {ts : List TState}
variable {views past : ℕ → View}

/-- past n is the view after event n. It records that event's timestamp
at its location. Program order and synchronization only increase views. -/
structure Notes (es : List Event) (views past : ℕ → View) : Prop where
  initial : past 0 = ⊥
  stamp : ∀ a ∈ es, past a.pos a.loc = a.ts
  seen : ∀ a ∈ es, past a.pos ≤ views a.tid
  grows : ∀ a b, ((execution es).po ⊔ (execution es).sw) a b → past a.pos ≤ past b.pos

theorem coherent (notes : Notes es views past) : (execution es).Coherent := by
  intro a cycle
  obtain ⟨b, hb, back⟩ := cycle
  obtain ⟨ha, hb', order⟩ := hb_forward hb
  cases back with
  | inl eq =>
    rw [eq] at order
    exact Nat.lt_irrefl _ order
  | inr eco =>
    have grow : past a.pos ≤ past b.pos :=
      le_of_transGen _ (fun e : Event => past e.pos) notes.grows a b hb
    obtain ⟨same, later⟩ := eco_later eco
    have le : a.ts ≤ b.ts := by
      rw [← notes.stamp a ha, ← notes.stamp b hb', same]
      exact grow a.loc
    cases later with
    | inl lt => exact Nat.not_lt_of_ge le lt
    | inr eq => exact Nat.lt_asymm order eq.2

/-- Add the new view to our notes. There are three ways to know about
an earlier event. It may be initial, in our thread, or a release we read. -/
theorem extend (run : Candidate P es ts) (notes : Notes es views past)
    {i : ℕ} {l : Label} {t : Time} {v : View}
    (grow : views i ≤ v) (at_loc : v (nextEvent es i l t).loc = t)
    (learn : ∀ a ∈ es, (execution (nextEvent es i l t :: es)).sw a (nextEvent es i l t) →
      past a.pos ≤ v) :
    Notes (nextEvent es i l t :: es) (Function.update views i v)
      (Function.update past (es.length + 1) v) := by
  let e := nextEvent es i l t
  have old : ∀ a ∈ es, Function.update past (es.length + 1) v a.pos = past a.pos := by
    intro a ha
    exact Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_le (run.bounds a ha).1)) _ _
  have now : Function.update past (es.length + 1) v e.pos = v :=
    Function.update_self _ _ _
  constructor
  · rw [Function.update_of_ne (Nat.zero_ne_add_one _)]
    exact notes.initial
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [now]
      exact at_loc
    · rw [old a ha]
      exact notes.stamp a ha
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [now]
      change v ≤ Function.update views i v i
      rw [Function.update_self]
    · rw [old a ha]
      by_cases same : a.tid = i
      · rw [same, Function.update_self]
        have h := notes.seen a ha
        rw [same] at h
        exact le_trans h grow
      · rw [Function.update_of_ne same]
        exact notes.seen a ha
  · intro a b edge
    have path : (execution (e :: es)).hb a b := .single edge
    obtain ⟨ha, hb, lt⟩ := hb_forward path
    have earlier : a ∈ es := by
      rcases List.mem_cons.mp ha with rfl | ha
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact False.elim (Nat.lt_irrefl _ lt)
        · exact False.elim (Nat.lt_asymm lt (run.before hb))
      · exact ha
    rw [old a earlier]
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [now]
      cases edge with
      | inl po =>
        cases po.2.2.2 with
        | inl init => rw [init, notes.initial]; exact bot_le
        | inr same =>
          have h := notes.seen a earlier
          rw [same] at h
          exact le_trans h grow
      | inr sw => exact learn a earlier sw
    · rw [old b hb]
      apply notes.grows
      cases edge with
      | inl po => exact Or.inl ⟨earlier, hb, po.2.2⟩
      | inr sw => exact Or.inr ⟨sw.1, ⟨earlier, hb, sw.2.1.2.2⟩, sw.2.2⟩

/-- Every message came from a write. A release carries the full view
recorded for that write. Other writes can carry less. -/
def Saved (es : List Event) (s : VMem) (past : ℕ → View) : Prop :=
  ∀ m ∈ s.msgs, ∃ w ∈ es, Matches w m ∧ m.view ≤ past w.pos ∧
    (w.release → past w.pos = m.view)

structure Recorded (P : Program) (es : List Event) (ts : List TState)
    (s : VMem) (past : ℕ → View) : Prop where
  trace : Candidate P es ts
  count : Counts es s
  bound : ∀ i, s.views i ≤ countWrites es
  notes : Notes es s.views past
  saved : Saved es s past

theorem initial (P : Program) :
    Recorded P initialEvents (init P start).threads start (fun _ => ⊥) := by
  refine ⟨.start, counts_start, fun _ => bot_le, ?_, ?_⟩
  · constructor
    · rfl
    · intro a ha
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
      rfl
    · intro a _
      exact le_rfl
    · intro a b _
      exact le_rfl
  · intro m hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    exact ⟨initialWrite x, List.mem_map.mpr ⟨x, hx, rfl⟩, ⟨trivial, rfl, rfl, rfl⟩,
      le_rfl, fun _ => rfl⟩

variable {s : VMem}

/-- When we add an event, the entries for the old messages still work. -/
theorem keep (h : Recorded P es ts s past) (e : Event) (v : View)
    {m : Msg} (hm : m ∈ s.msgs) :
    ∃ w ∈ e :: es, Matches w m ∧
      m.view ≤ Function.update past (es.length + 1) v w.pos ∧
      (w.release → Function.update past (es.length + 1) v w.pos = m.view) := by
  obtain ⟨w, hw, eq, le, rel⟩ := h.saved m hm
  refine ⟨w, List.mem_cons_of_mem _ hw, eq, ?_⟩
  have ne := Nat.ne_of_lt (Nat.lt_succ_of_le (h.trace.bounds w hw).1)
  rw [Function.update_of_ne ne]
  exact ⟨le, rel⟩

theorem single_le {x : Loc} {t : Time} {v : View} (le : t ≤ v x) :
    View.single x t ≤ v := by
  intro y
  by_cases same : y = x
  · subst y
    simpa [View.single] using le
  · simp [View.single, same]

theorem update_le {vs : ℕ → View} {v limit : View} (i : ℕ)
    (old : ∀ j, vs j ≤ limit) (new : v ≤ limit) :
    ∀ j, Function.update vs i v j ≤ limit := by
  intro j
  by_cases same : j = i
  · rw [same, Function.update_self]
    exact new
  · rw [Function.update_of_ne same]
    exact old j

/-- Recording a store. Only the counter at x changes. -/
theorem record_store (h : Recorded P es ts s past)
    {i : ℕ} {t' : TState} {x : Loc} {val : ℕ} {o : Mode}
    (hi : i < ts.length) (ht : TStep ts[i] (.W x val o) t') :
    ∃ es' past', Recorded P es' (ts.set i t') (write s i x val o) past' := by
  let t := countWrites es x + 1
  let e := nextEvent es i (.W x val o) t
  let v := s.views i ⊔ View.single x t
  have old : ∀ j, s.views j ≤ countWrites (e :: es) := by
    intro j y
    by_cases same : x = y
    · simpa [e, nextEvent, countWrites, same] using Nat.le.step (h.bound j y)
    · simpa [e, nextEvent, countWrites, same] using h.bound j y
  have at_x : v x = t := by
    change max (s.views i x) (View.single x t x) = t
    rw [show View.single x t x = t by simp [View.single]]
    exact Nat.max_eq_right (Nat.le.step (h.bound i x))
  refine ⟨e :: es, Function.update past (es.length + 1) v,
    .store h.trace hi ht, counts_write h.count i x val o, ?_, ?_, ?_⟩
  · simp only [write, h.count x]
    apply update_le i old
    apply sup_le (old i)
    apply single_le
    simp [e, nextEvent, countWrites]
  · simp only [write, h.count x]
    apply extend h.trace h.notes le_sup_left at_x
    intro a ha sw
    cases sw.2.2
  · intro m hm
    simp only [write, h.count x, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | rfl
    · exact keep h e v hm
    · refine ⟨e, List.mem_cons_self, ⟨trivial, rfl, rfl, rfl⟩, ?_⟩
      change (_ ≤ Function.update past (es.length + 1) v (es.length + 1)) ∧
        (o = .rel → Function.update past (es.length + 1) v (es.length + 1) = _)
      rw [Function.update_self]
      by_cases rel : o = .rel
      · simp [rel, v, t]
      · simp [rel]
        exact le_sup_right

/-- Recording a load. Its timestamp is the one on the chosen message.
The read rule gives the lower bound. The source write gives the upper bound. -/
theorem record_load (h : Recorded P es ts s past)
    {i : ℕ} {t' : TState} {x : Loc} {o : Mode} {m : Msg}
    (hi : i < ts.length) (ht : TStep ts[i] (.R x m.val o) t')
    (hm : m ∈ s.msgs) (hx : m.loc = x) (fresh : s.views i x ≤ m.ts) :
    ∃ es' past', Recorded P es' (ts.set i t')
        ⟨s.msgs, Function.update s.views i
          (s.views i ⊔ View.single x m.ts ⊔ (if o = .acq then m.view else ⊥))⟩ past' := by
  obtain ⟨w, hw, ⟨write, loc, value, stamp⟩, below, rel⟩ := h.saved m hm
  have same : w.loc = x := loc.trans hx
  let e := nextEvent es i (.R x m.val o) m.ts
  let extra : View := if o = .acq then m.view else ⊥
  let v := s.views i ⊔ View.single x m.ts ⊔ extra
  have carried : extra ≤ past w.pos := by
    unfold extra
    split
    · exact below
    · exact bot_le
  have last : past w.pos x = m.ts := by
    rw [← same, h.notes.stamp w hw, stamp]
  have at_x : v x = m.ts := by
    change max (max (s.views i x) (View.single x m.ts x)) (extra x) = m.ts
    rw [show View.single x m.ts x = m.ts by simp [View.single], Nat.max_eq_right fresh]
    exact Nat.max_eq_left (le_trans (carried x) (le_of_eq last))
  have candidate : Candidate P (e :: es) (ts.set i t') := by
    unfold e
    rw [← stamp]
    exact .load h.trace hi ht hw write same value
  refine ⟨e :: es, Function.update past (es.length + 1) v,
    candidate, h.count, ?_, ?_, ?_⟩
  · change ∀ j, Function.update s.views i v j ≤ countWrites es
    apply update_le i h.bound
    have bound := le_trans (h.notes.seen w hw) (h.bound w.tid)
    apply sup_le
    · apply sup_le (h.bound i)
      apply single_le
      rw [← last]
      exact bound x
    · exact le_trans carried bound
  · apply extend h.trace h.notes (le_trans le_sup_left le_sup_left) at_x
    intro a ha sw
    obtain ⟨release, ⟨_, _, _, wa, _, ax, time, _⟩, acquire⟩ := sw
    have eq : a = w := h.trace.unique_write ha hw wa write
      (ax.trans same.symm) (time.trans stamp.symm)
    subst a
    rw [rel release]
    change o = .acq at acquire
    have got : extra = m.view := if_pos acquire
    exact le_trans (le_of_eq got.symm) (show extra ≤ v from le_sup_right)
  · intro a ha
    exact keep h e v ha

theorem record_run {s' : Sys VMem}
    (run : Relation.ReflTransGen (SysStep VStep (fun _ _ => False)) (init P start) s') :
    ∃ es past, Recorded P es s'.threads s'.mem past := by
  induction run with
  | refl => exact ⟨_, _, initial P⟩
  | tail _ step ih =>
    obtain ⟨es, past, h⟩ := ih
    cases step with
    | silent impossible => cases impossible
    | step i hi ht memory =>
      cases memory with
      | read m hm hx fresh => exact record_load h hi ht hm hx fresh
      | write time view =>
        subst_vars
        exact record_store h hi ht

end Record

theorem soundness (P : Program) (o : Outcome) :
    ViewAllowed P o → GraphAllowed P o := by
  intro h
  obtain ⟨s, run, done, regs⟩ := h
  obtain ⟨es, past, record⟩ := Record.record_run run
  exact ⟨es, s.threads, record.trace, ⟨Record.coherent record.notes, record.trace.order⟩,
    done, regs⟩

end WM
