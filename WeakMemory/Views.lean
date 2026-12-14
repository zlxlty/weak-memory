import WeakMemory.Machine

/-! The append-only view machine. The initial memory covers the four test locations. -/

namespace WM

/-- A timestamp orders the writes to one location. -/
abbrev Time := ℕ

/-- A view gives, for each location, the newest timestamp known.
    `≤` and `⊔` on views are pointwise, from Mathlib's lattice on functions. -/
abbrev View := Loc → Time

/-- The view that knows timestamp `t` at `x` and nothing else. -/
def View.single (x : Loc) (t : Time) : View := fun y => if y = x then t else 0

/-- A message is a write stored in memory. -/
structure Msg where
  loc  : Loc
  val  : ℕ
  ts   : Time
  view : View      -- the message view

/-- Memory state: all messages so far, and one thread view per thread. -/
structure VMem where
  msgs  : List Msg
  views : ℕ → View

/-- The largest timestamp at `x` (0 if there is no message at `x`).
    `filter` keeps the messages at `x`; `foldl` walks the list and keeps the max. -/
def maxTs (msgs : List Msg) (x : Loc) : Time :=
  (msgs.filter (fun m => m.loc == x)).foldl (fun t m => max t m.ts) 0

/-- The memory step of the view machine (append-only, no promises). -/
inductive VStep : ℕ → VMem → Label → VMem → Prop where
  | read {i S x o} (m : Msg) (hm : m ∈ S.msgs) (hx : m.loc = x)
      (hts : S.views i x ≤ m.ts) :
      VStep i S (Label.R x m.val o)
        ⟨S.msgs, Function.update S.views i
          (S.views i ⊔ View.single x m.ts ⊔ (if o = .acq then m.view else ⊥))⟩
  | write {i S x v o t V'}
      (ht : t = maxTs S.msgs x + 1)
      (hV : V' = S.views i ⊔ View.single x t) :
      VStep i S (Label.W x v o)
        ⟨S.msgs ++ [⟨x, v, t, if o = .rel then V' else View.single x t⟩],
         Function.update S.views i V'⟩

/-- Views only grow. -/
example (V W : View) : V ≤ V ⊔ W := le_sup_left
example (V W : View) (x : Loc) : (V ⊔ W) x = max (V x) (W x) := rfl

/-! A small executable copy of the same rules, to watch the views in MP. -/

def write (S : VMem) (i : ℕ) (x : Loc) (v : ℕ) (o : Mode) : VMem :=
  let t  := maxTs S.msgs x + 1
  let V' := S.views i ⊔ View.single x t
  ⟨S.msgs ++ [⟨x, v, t, if o = .rel then V' else View.single x t⟩],
   Function.update S.views i V'⟩

/-- Read the message at `x` with timestamp `t`, if the rules allow it. -/
def readAt (S : VMem) (i : ℕ) (x : Loc) (t : Time) (o : Mode) : Option VMem :=
  match S.msgs.find? (fun m => m.loc == x && m.ts == t) with
  | none   => none
  | some m =>
    if S.views i x ≤ m.ts then
      some ⟨S.msgs, Function.update S.views i
        (S.views i ⊔ View.single x m.ts ⊔ (if o = .acq then m.view else ⊥))⟩
    else none

/-- The values thread `i` may read at `x` now.
    `&&` is "and" on `Bool`. `decide p` turns a decidable `Prop` `p` into a `Bool`
    (this is the function `decide`, not the tactic used to prove a proposition). -/
def readable (S : VMem) (i : ℕ) (x : Loc) : List ℕ :=
  (S.msgs.filter (fun m => m.loc == x && decide (S.views i x ≤ m.ts))).map (·.val)

/-- Each of the four test locations starts with one message: value 0 at timestamp 0. -/
def start : VMem :=
  ⟨["x", "y", "data", "flag"].map (fun x => ⟨x, 0, 0, ⊥⟩), fun _ => ⊥⟩

/-- MP: thread 0 writes data then flag (mode `wmode`); thread 1 reads
    flag = 1 (mode `rmode`). Which values of data can thread 1 read next? -/
def mpAfterFlag (wmode rmode : Mode) : Option (List ℕ) := do
  let S := write (write start 0 "data" 42 .rlx) 0 "flag" 1 wmode
  let S ← readAt S 1 "flag" 1 rmode   -- if readAt gives none, the result is none
  return readable S 1 "data"

/-- SB: both writes first, then both reads. -/
def sbReads : List ℕ × List ℕ :=
  let S := write (write start 0 "x" 1 .rel) 1 "y" 1 .rel
  (readable S 0 "y", readable S 1 "x")

/-- CoRR: after reading x = 1, the same thread cannot read x = 0 again. -/
def corr : Option (List ℕ) := do
  let S := write start 0 "x" 1 .rlx
  let S ← readAt S 1 "x" 1 .rlx
  return readable S 1 "x"

end WM
