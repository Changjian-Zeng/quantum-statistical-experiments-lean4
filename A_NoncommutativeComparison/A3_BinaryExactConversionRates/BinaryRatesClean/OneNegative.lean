import TrimLine
import UniqueNegative
import Descend

noncomputable section
namespace SingleSign
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge JointGrid WindowBridge Filter JointLift
open scoped MatrixOrder ComplexOrder Kronecker Topology
set_option maxHeartbeats 1600000

variable {I D F O : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype F] [DecidableEq F] [Fintype O] [DecidableEq O]

variable {L : Type} {w : L → ℝ} {f : Packet L → ℝ}

variable {X Y : Packet L} {p : ℝ → ℝ → Prop}

theorem supported_iff [Fintype L] [DecidableEq L] (hw : OpenPowers w) (r : Reading w f)
    (P : L → Prop) : (∀ i, ¬ P i → coeff w f i = 0) ↔
      ∃ g, Reading (selected w P) g ∧ ∀ X, f X = g (trim P X) := by
  refine ⟨fun off => descend_reading hw r off,?_⟩
  rintro ⟨g,rg,h⟩
  exact coeff_outside hw rg h

theorem standard_reading [Finite L] (hw : OpenPowers w) (r : Reading w f) :
    ∃ P : L → Prop, Standard w P ∧
      ∃ g, Reading (selected w P) g ∧ ∀ X, f X = g (trim P X) := by
  classical
  let _ := Fintype.ofFinite L
  let P := fun i => 0 < w i ∨ 0 < coeff w f i
  refine ⟨P,⟨fun _ h => Or.inl h,?_⟩,(supported_iff hw r P).mp ?_⟩
  · intro i j hi hj a b
    exact negative_unique hw r a b (hi.resolve_left a.not_gt) (hj.resolve_left b.not_gt)
  · intro i hi
    exact le_antisymm (le_of_not_gt (fun h => hi (Or.inr h))) (coeff_nonneg hw r i)

theorem check_iff [Finite L] (hw : OpenPowers w) :
    CheckFamily w X Y p ↔ CheckSubsets w X Y p := by
  refine ⟨fun h P _ => check_restrict h P,?_⟩
  intro h f r
  obtain ⟨P,hP,g,rg,e⟩ := standard_reading hw r
  rw [e X,e Y]
  exact h P hP g rg

theorem readings_iff [Finite L] (hw : OpenPowers w) :
    AllReadings w X Y ↔
      ∀ P : L → Prop, Standard w P →
        AllReadings (selected w P) (trim P X) (trim P Y) :=
  check_iff (X:=X) (Y:=Y) (p:=fun a b => a ≤ b) hw

theorem positive_support [Fintype L] [DecidableEq L] (hw : OpenPowers w) (r : Reading w f) :
    ∃ P : L → Prop, (∃ i, P i) ∧ Few w P ∧
      ∃ g, Reading (selected w P) g ∧ (∀ X, f X = g (trim P X)) ∧
        ∀ i, 0 < coeff (selected w P) g i := by
  let P := fun i => 0 < coeff w f i
  have off (i : L) (h : ¬ P i) : coeff w f i = 0 :=
    le_antisymm (le_of_not_gt h) (coeff_nonneg hw r i)
  obtain ⟨g,rg,e⟩ := (supported_iff hw r P).mp off
  refine ⟨P,?_,fun i j a b hi hj => negative_unique hw r hi hj a b,g,rg,e,?_⟩
  · by_contra! h
    have v := Finset.sum_eq_zero (s:=Finset.univ) fun i _ => off i (h i)
    exact one_ne_zero ((coeff_sum hw r).symm.trans v)
  · intro i
    rw [coeff_trim e]
    exact i.property

end SingleSign
#print axioms SingleSign.supported_iff
#print axioms SingleSign.standard_reading
#print axioms SingleSign.check_iff
#print axioms SingleSign.readings_iff
#print axioms SingleSign.positive_support
