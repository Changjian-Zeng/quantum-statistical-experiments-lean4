import RowMaps
import RowMonotone

noncomputable section
namespace RowCompare
open QuantumCommon RowLists ListSpectrum
open scoped Classical ENNReal
set_option maxHeartbeats 2200000
variable {T : Type} {X : Table T}

instance sameTable : Setoid (ArrayTable X) where
  r A B := prior A B ∧ prior B A
  iseqv := ⟨fun _ => ⟨refl _,refl _⟩,
    fun h => h.symm,fun h k => ⟨trans h.1 k.1,trans k.2 h.2⟩⟩

abbrev System (X : Table T) := Quotient (sameTable (X := X))
def state (A : ArrayTable X) : System X := Quotient.mk _ A

def reaches : System X → System X → Prop :=
  Quotient.lift₂ prior fun _ _ _ _ a b =>
    propext ⟨fun h => trans (trans a.2 h) b.1,fun h => trans (trans a.1 h) b.2⟩

instance sysOne : One (System X) := ⟨state (atom X)⟩
instance sysSum : Add (System X) :=
  ⟨Quotient.lift₂ (fun A B => state (stack A B))
    fun _ _ _ _ a b => Quotient.sound ⟨prior_sum a.1 b.1,prior_sum a.2 b.2⟩⟩
instance sysProd : Mul (System X) :=
  ⟨Quotient.lift₂ (fun A B => state (join A B))
    fun _ _ _ _ a b => Quotient.sound ⟨prior_prod a.1 b.1,prior_prod a.2 b.2⟩⟩

theorem relabel_eq {A B : ArrayTable X} (e : A.I ≃ B.I)
    (h : ∀ t i, A.row t i = B.row t (e i)) : state A = state B :=
  Quotient.sound ⟨relabel e h,relabel e.symm fun t j => by rw [h,e.apply_symm_apply]⟩

theorem sys_mul_comm (a b : System X) : a*b = b*a := by
  refine Quotient.inductionOn₂ a b fun A B => ?_
  change state (join A B) = state (join B A)
  exact relabel_eq (Equiv.prodComm A.I B.I) fun _ _ => mul_comm _ _

theorem sys_mul_one (a : System X) : a*1 = a := by
  refine Quotient.inductionOn a fun A => ?_
  change state (join A (atom X)) = state A
  exact relabel_eq (Equiv.prodUnique A.I Unit) fun _ _ => mul_one _

theorem sys_distrib (a b c : System X) : a*(b+c) = a*b+a*c := by
  refine Quotient.inductionOn₃ a b c fun A B C => ?_
  change state (join A (stack B C)) = state (stack (join A B) (join A C))
  refine relabel_eq (Equiv.prodSumDistrib A.I B.I C.I) fun t i => ?_
  change A.I × (B.I ⊕ C.I) at i
  obtain ⟨a,b|c⟩ := i <;> rfl

instance sysProducts : Products (System X) where
  mul_comm := sys_mul_comm
  mul_one := sys_mul_one
  one_mul a := by rw [sys_mul_comm,sys_mul_one]
  npow := npowRec
  mul_assoc a b c := by
    refine Quotient.inductionOn₃ a b c fun A B C => ?_
    change state (join (join A B) C) = state (join A (join B C))
    exact relabel_eq (Equiv.prodAssoc A.I B.I C.I) fun _ _ => mul_assoc _ _ _
  add_comm a b := by
    refine Quotient.inductionOn₂ a b fun A B => ?_
    change state (stack A B) = state (stack B A)
    refine relabel_eq (Equiv.sumComm A.I B.I) fun t i => ?_
    cases i <;> rfl
  add_assoc a b c := by
    refine Quotient.inductionOn₃ a b c fun A B C => ?_
    change state (stack (stack A B) C) = state (stack A (stack B C))
    refine relabel_eq (Equiv.sumAssoc A.I B.I C.I) fun t i => ?_
    change (A.I ⊕ B.I) ⊕ C.I at i
    rcases i with (a|b)|c <;> rfl
  left_distrib := sys_distrib
  right_distrib a b c := by rw [sys_mul_comm,sys_distrib,sys_mul_comm c,sys_mul_comm c]

theorem reaches_law (X : Table T) : Compatible (reaches (X := X)) := by
  refine ⟨fun x => Quotient.inductionOn x refl,fun {x y z} =>
    Quotient.inductionOn₃ x y z fun _ _ _ => trans,?_,?_⟩
  · intro x y h z
    revert h
    exact Quotient.inductionOn₃ x y z fun _ _ C h => prior_sum h (refl C)
  intro x y h z
  revert h
  exact Quotient.inductionOn₃ x y z fun _ _ C h => prior_prod h (refl C)

end RowCompare

#print axioms RowCompare.sameTable
#print axioms RowCompare.System
#print axioms RowCompare.state
#print axioms RowCompare.reaches
#print axioms RowCompare.sysOne
#print axioms RowCompare.sysSum
#print axioms RowCompare.sysProd
#print axioms RowCompare.relabel_eq
#print axioms RowCompare.sys_mul_comm
#print axioms RowCompare.sys_mul_one
#print axioms RowCompare.sys_distrib
#print axioms RowCompare.sysProducts
#print axioms RowCompare.reaches_law
