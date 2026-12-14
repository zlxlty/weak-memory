import WeakMemory.Certificates
import WeakMemory.MessagePassing

/-! A candidate execution says who ran and which write each load read.
We list events in reverse order so that adding one event is just cons.
The position numbers give a proposed ordering of po, rf and mo. -/

namespace WM

/-- pos orders the whole execution. ts counts writes to just one location.
A load uses the timestamp of the write it reads, even when two writes
have the same value. The initial writes all have position 0. -/
structure Event where
  pos : ℕ
  tid : ℕ
  lab : Label
  ts : Time

namespace Event

def loc (e : Event) : Loc :=
  match e.lab with
  | .W x _ _ | .R x _ _ => x

def val (e : Event) : ℕ :=
  match e.lab with
  | .W _ v _ | .R _ v _ => v

def isWrite (e : Event) : Prop :=
  match e.lab with
  | .W _ _ _ => True
  | .R _ _ _ => False

def release (e : Event) : Prop :=
  match e.lab with
  | .W _ _ o => o = .rel
  | .R _ _ _ => False

def acquire (e : Event) : Prop :=
  match e.lab with
  | .R _ _ o => o = .acq
  | .W _ _ _ => False

end Event

def initialWrite (x : Loc) : Event := ⟨0, 0, .W x 0 .rlx, 0⟩
def initialEvents := ["x", "y", "data", "flag"].map initialWrite

def nextEvent (es : List Event) (i : ℕ) (l : Label) (t : Time) : Event :=
  ⟨es.length + 1, i, l, t⟩

/-- Count the writes to x, excluding the initial writes at position 0. -/
def countWrites (es : List Event) (x : Loc) : ℕ :=
  match es with
  | [] => 0
  | e :: rest =>
    match e.lab with
    | .W y _ _ => if e.pos ≠ 0 ∧ y = x then countWrites rest x + 1 else countWrites rest x
    | .R _ _ _ => countWrites rest x

/-- A write gets its number in modification order. A read names an
earlier write by its location and number. It must copy that write's value.
At this point a read can still choose a write that is too old. -/
inductive Candidate (P : Program) : List Event → List TState → Prop where
  | start : Candidate P initialEvents (init P WM.start).threads
  | store {es ts i t' x v o}
      (prev : Candidate P es ts) (hi : i < ts.length)
      (ht : TStep ts[i] (.W x v o) t') :
      Candidate P (nextEvent es i (.W x v o) (countWrites es x + 1) :: es) (ts.set i t')
  | load {es ts i t' x v o w}
      (prev : Candidate P es ts) (hi : i < ts.length)
      (ht : TStep ts[i] (.R x v o) t')
      (hw : w ∈ es) (write : w.isWrite) (hx : w.loc = x) (hv : w.val = v) :
      Candidate P (nextEvent es i (.R x v o) w.ts :: es) (ts.set i t')

def execution (es : List Event) : Graph Event where
  po a b := a ∈ es ∧ b ∈ es ∧ a.pos < b.pos ∧ (a.pos = 0 ∨ a.tid = b.tid)
  rf a b := a ∈ es ∧ b ∈ es ∧ a.pos < b.pos ∧ a.isWrite ∧ ¬ b.isWrite ∧
    a.loc = b.loc ∧ a.ts = b.ts ∧ a.val = b.val
  mo a b := a ∈ es ∧ b ∈ es ∧ a.isWrite ∧ b.isWrite ∧ a.loc = b.loc ∧ a.ts < b.ts
  isRel := Event.release
  isAcq := Event.acquire

def Consistent (G : Graph Event) : Prop :=
  G.Coherent ∧ G.NoThinAir ∧ G.SRAOrder

def GraphAllowed (P : Program) (o : Outcome) : Prop :=
  ∃ es ts, Candidate P es ts ∧ Consistent (execution es) ∧
    (∀ t ∈ ts, t.code = []) ∧ ts.map (·.regs) = o

namespace Candidate

variable {P : Program} {es : List Event} {ts : List TState}

/-- Two useful bounds on the numbers in an execution. -/
theorem bounds (h : Candidate P es ts) (a : Event) (ha : a ∈ es) :
    a.pos ≤ es.length ∧ a.ts ≤ countWrites es a.loc := by
  induction h generalizing a with
  | start =>
    simp [initialEvents] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> decide
  | @store es ts i t' x v o prev hi ht ih =>
    cases List.mem_cons.mp ha with
    | inl eq =>
      subst a
      simp [nextEvent, Event.loc, countWrites]
    | inr old =>
      obtain ⟨p, t⟩ := ih a old
      refine ⟨Nat.le.step p, ?_⟩
      by_cases same : x = a.loc
      · simpa [nextEvent, countWrites, same] using Nat.le.step t
      · simpa [nextEvent, countWrites, same] using t
  | load prev hi ht hw write hx hv ih =>
    cases List.mem_cons.mp ha with
    | inl eq =>
      subst a
      have bound := (ih _ hw).2
      rw [hx] at bound
      exact ⟨Nat.le_refl _, bound⟩
    | inr old =>
      obtain ⟨p, t⟩ := ih a old
      exact ⟨Nat.le.step p, t⟩

theorem before (h : Candidate P es ts) {a : Event} (ha : a ∈ es)
    {i : ℕ} {l : Label} {t : Time} : a.pos < (nextEvent es i l t).pos :=
  Nat.lt_succ_of_le (h.bounds a ha).1

/-- At each location the numbering of the writes agrees with their order. -/
theorem mo_forward (h : Candidate P es ts) {a b : Event}
    (edge : (execution es).mo a b) : a.pos < b.pos := by
  induction h with
  | start =>
    obtain ⟨ha, hb, _, _, _, lt⟩ := edge
    have zero : ∀ e ∈ initialEvents, e.ts = 0 := by
      intro e he
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp he
      rfl
    rw [zero a ha, zero b hb] at lt
    exact False.elim (Nat.lt_irrefl _ lt)
  | @store es ts i t' x v o prev hi ht ih =>
    obtain ⟨ha, hb, wa, wb, same, lt⟩ := edge
    rcases List.mem_cons.mp ha with rfl | ha
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact False.elim (Nat.lt_irrefl _ lt)
      · have bound := (prev.bounds b hb).2
        rw [← same] at bound
        exact False.elim (Nat.not_lt_of_ge (Nat.le.step bound) lt)
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact prev.before ha
      · exact ih ⟨ha, hb, wa, wb, same, lt⟩
  | load prev hi ht hw write hx hv ih =>
    obtain ⟨ha, hb, wa, wb, same, lt⟩ := edge
    rcases List.mem_cons.mp ha with rfl | ha
    · cases wa
    rcases List.mem_cons.mp hb with rfl | hb
    · cases wb
    exact ih ⟨ha, hb, wa, wb, same, lt⟩

theorem order (h : Candidate P es ts) :
    (execution es).NoThinAir ∧ (execution es).SRAOrder := by
  have forward : ∀ a b, ((execution es).po ⊔ (execution es).rf) a b → a.pos < b.pos := by
    intro a b edge
    cases edge with
    | inl po => exact po.2.2.1
    | inr rf => exact rf.2.2.1
  constructor
  · exact acyclic_of_lt _ Event.pos forward
  · apply acyclic_of_lt _ Event.pos
    intro a b edge
    cases edge with
    | inl e => exact forward a b e
    | inr mo => exact h.mo_forward mo

/-- Every load has a source even if other events have happened since. -/
theorem source (h : Candidate P es ts) {a : Event} (ha : a ∈ es) :
    a.isWrite ∨ ∃ w, (execution es).rf w a := by
  induction h with
  | start =>
    simp [initialEvents] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> exact Or.inl trivial
  | store prev hi ht ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Or.inl trivial
    rcases ih ha with write | ⟨w, hw, _, rest⟩
    · exact Or.inl write
    · exact Or.inr ⟨w, List.mem_cons_of_mem _ hw, List.mem_cons_of_mem _ ha, rest⟩
  | @load es ts i t' x v o w prev hi ht hw write hx hv ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Or.inr ⟨w, List.mem_cons_of_mem _ hw, List.mem_cons_self,
        prev.before hw, write, id, hx, rfl, hv⟩
    rcases ih ha with wa | ⟨u, hu, _, rest⟩
    · exact Or.inl wa
    · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ ha, rest⟩

end Candidate

/-- A read that skipped a later write would close a cycle if the
reader already knew about a newer event at this location. -/
theorem read_bound {P : Program} {es : List Event} {ts : List TState}
    (h : Candidate P es ts) (coh : (execution es).Coherent) {w r a : Event}
    (rf : (execution es).rf w r) (ha : a ∈ es) (same : a.loc = w.loc)
    (hb : (execution es).hb a r) : a.ts ≤ w.ts := by
  apply Nat.le_of_not_lt
  intro lt
  apply coh a
  refine ⟨r, hb, Or.inr ?_⟩
  obtain ⟨hw, _, _, ww, _⟩ := (show (execution es).rf w r from rf)
  cases h.source ha with
  | inl wa =>
    have fr : (execution es).fr r a := ⟨w, rf, hw, ha, ww, wa, same.symm, lt⟩
    exact .single (Or.inr fr)
  | inr read =>
    obtain ⟨u, edge⟩ := read
    obtain ⟨hu, _, _, wu, _, loc, stamp, _⟩ := (show (execution es).rf u a from edge)
    have fr : (execution es).fr r u :=
      ⟨w, rf, hw, hu, ww, wu, (loc.trans same).symm, stamp ▸ lt⟩
    exact .tail (.single (Or.inr fr)) (Or.inl (Or.inl edge))

end WM
