import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation
import Mathlib.Order.Lattice

/-! Graph predicates and two particular executions. Event labels are implicit in these examples. -/

namespace WM

open Relation   -- Mathlib's `Relation.TransGen r`: a path of one or more `r` edges

/-! Relations on events are functions `E → E → Prop`.
    `r ⊔ s` is their union: `(r ⊔ s) a b` means `r a b ∨ s a b`. -/

section Rel          -- `section … end` limits the scope of `variable`
variable {E : Type}  -- every definition below gets the argument `{E : Type}`

/-- `r ⨾ s`: first an `r` edge, then an `s` edge. -/
def seq (r s : E → E → Prop) : E → E → Prop := fun a c => ∃ b, r a b ∧ s b c

/-- `r?`: zero or one `r` edge. -/
def opt (r : E → E → Prop) : E → E → Prop := fun a b => a = b ∨ r a b

def Irreflexive (r : E → E → Prop) : Prop := ∀ a, ¬ r a a

/-- No cycle: no event reaches itself by one or more edges. -/
def Acyclic (r : E → E → Prop) : Prop := Irreflexive (TransGen r)
end Rel

/-- An execution graph over events `E`. The model gets `po`, `rf`, `mo`
    and the modes; everything else is derived. -/
structure Graph (E : Type) where
  po : E → E → Prop        -- program order
  rf : E → E → Prop        -- reads-from: write → read
  mo : E → E → Prop        -- modification order: write → later write, same location
  isRel : E → Prop         -- the event is a release write
  isAcq : E → Prop         -- the event is an acquire read

namespace Graph
variable {E : Type} (G : Graph E)

/-- from-read: `r` reads `w₀`, and `w` comes after `w₀` in `mo`. -/
def fr : E → E → Prop := fun r w => ∃ w₀, G.rf w₀ r ∧ G.mo w₀ w
/-- extended coherence order -/
def eco : E → E → Prop := TransGen (G.rf ⊔ G.mo ⊔ G.fr)
/-- synchronizes-with: a release write read by an acquire read -/
def sw : E → E → Prop := fun w r => G.isRel w ∧ G.rf w r ∧ G.isAcq r
/-- happens-before -/
def hb : E → E → Prop := TransGen (G.po ⊔ G.sw)

def SC       : Prop := Acyclic (G.po ⊔ G.rf ⊔ G.mo ⊔ G.fr)
def Coherent : Prop := Irreflexive (seq G.hb (opt G.eco))
def NoThinAir : Prop := Acyclic (G.po ⊔ G.rf)
/-- The extra rule of SRA. -/
def SRAOrder : Prop := Acyclic (G.po ⊔ G.rf ⊔ G.mo)
end Graph

/-! The MP graph with the weak outcome r1 = 1, r2 = 0. -/

inductive Ev where
  | iD | iF    -- initial writes: data = 0, flag = 0
  | wD | wF    -- T0: data := 42, flag := 1
  | rF | rD    -- T1: r1 := flag (reads 1), r2 := data (reads 0)
  deriving DecidableEq

open Ev

-- Several patterns may share one result: `| iD, wD | iD, wF => True`.
def mpPo : Ev → Ev → Prop
  | iD, wD | iD, wF | iD, rF | iD, rD => True
  | iF, wD | iF, wF | iF, rF | iF, rD => True
  | wD, wF | rF, rD => True
  | _, _ => False

def mpRf : Ev → Ev → Prop
  | wF, rF | iD, rD => True
  | _, _ => False

def mpMo : Ev → Ev → Prop
  | iD, wD | iF, wF => True
  | _, _ => False

/-- `flagRelAcq` says whether the flag write is `rel` and the flag read is `acq`.
    `where` lists the fields of the structure one by one. -/
def mpGraph (flagRelAcq : Bool) : Graph Ev where
  po := mpPo
  rf := mpRf
  mo := mpMo
  isRel e := flagRelAcq = true ∧ e = wF
  isAcq e := flagRelAcq = true ∧ e = rF

/-- With release/acquire, the weak outcome breaks coherence:
    wD →hb rD (through sw) and rD →fr wD. -/
theorem mp_relAcq_not_coherent : ¬ (mpGraph true).Coherent := by
  intro h
  apply h Ev.wD
  -- wD →po wF →sw rF →po rD
  have e1 : (mpGraph true).po wD wF := trivial
  have e2 : (mpGraph true).sw wF rF := ⟨⟨rfl, rfl⟩, trivial, ⟨rfl, rfl⟩⟩
  have e3 : (mpGraph true).po rF rD := trivial
  have hb : (mpGraph true).hb wD rD :=
    .tail (.tail (.single (Or.inl e1)) (Or.inr e2)) (Or.inl e3)
  -- rD reads iD, and iD →mo wD
  have fr : (mpGraph true).fr rD wD := ⟨iD, trivial, trivial⟩
  exact ⟨rD, hb, Or.inr (TransGen.single (Or.inr fr))⟩

/-! SB with the weak outcome has an SC cycle: wx →po ry →fr wy →po rx →fr wx. -/

inductive SBEv where
  | ix | iy | wx | ry | wy | rx
  deriving DecidableEq

open SBEv

def sbGraph : Graph SBEv where
  po a b := (a = ix ∨ a = iy) ∧ (b ≠ ix ∧ b ≠ iy) ∨ (a = wx ∧ b = ry) ∨ (a = wy ∧ b = rx)
  rf a b := (a = iy ∧ b = ry) ∨ (a = ix ∧ b = rx)
  mo a b := (a = ix ∧ b = wx) ∨ (a = iy ∧ b = wy)
  isRel e := e = wx ∨ e = wy
  isAcq e := e = ry ∨ e = rx

theorem sb_not_SC : ¬ sbGraph.SC := by
  intro h
  apply h wx
  have e1 : (sbGraph.po ⊔ sbGraph.rf ⊔ sbGraph.mo ⊔ sbGraph.fr) wx ry :=
    Or.inl (Or.inl (Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have e2 : (sbGraph.po ⊔ sbGraph.rf ⊔ sbGraph.mo ⊔ sbGraph.fr) ry wy :=
    Or.inr ⟨iy, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
  have e3 : (sbGraph.po ⊔ sbGraph.rf ⊔ sbGraph.mo ⊔ sbGraph.fr) wy rx :=
    Or.inl (Or.inl (Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  have e4 : (sbGraph.po ⊔ sbGraph.rf ⊔ sbGraph.mo ⊔ sbGraph.fr) rx wx :=
    Or.inr ⟨ix, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
  exact .tail (.tail (.tail (.single e1) e2) e3) e4

end WM
