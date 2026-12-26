import QuantumSpectral.MeetWrongOrder
import QuantumSpectral.MeetActual

/-! Even retaining both individual hulls does not repair the incorrect order.
The failure holds for every radial level between the two rates. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {X : Space 4} {r a : ℝ}

def shortLeft (r : ℝ) := singleSet (Real.exp r • shortP)
def shortRight (r : ℝ) := singleSet (Real.exp r • shortQ)

def shortPremature (r : ℝ) :=
  hull (shortLeft r) ∪ hull (shortRight r) ∪
    hull ((shortLeft r ∪ shortRight r) ∩ {Y | shortJ * Y = Y})

theorem short_premature_eq (r : ℝ) :
    shortPremature r = hull (shortLeft r) ∪ hull (shortRight r) := by
  have sub : (shortLeft r ∪ shortRight r) ∩ {Y | shortJ * Y = Y} ⊆ shortLeft r := by
    rintro Y ⟨l|l,j⟩
    · exact l
    unfold shortRight singleSet at l
    unfold shortLeft singleSet
    rw [single_gram_balls (shortP_flat.1.smul (Real.exp_pos r).le)]
    rw [single_gram_balls (shortQ_flat.1.smul (Real.exp_pos r).le)] at l
    rcases l with u|u
    · exact Or.inl u
    have g : shortJ * (Y*Yᴴ) = Y*Yᴴ := by rw [← Matrix.mul_assoc,show shortJ * Y = Y from j]
    have t := short_conjugate (A:=shortA) (show Y*Yᴴ ≤ Real.exp r • shortQ from u)
    rw [shortA_fixed (posSemidef_self_mul_conjTranspose Y) g,
      Matrix.mul_smul,Matrix.smul_mul,(shortA_compress shortQ_flat.1 shortA_Q).1] at t
    right
    refine t.trans ?_
    rw [Matrix.le_iff,← smul_sub]
    exact (Matrix.le_iff.mp shortCommon_leP).smul (Real.exp_pos _).le
  refine Set.Subset.antisymm (union_subset Subset.rfl ?_) subset_union_left
  intro Y hy
  left
  exact fun p hp b h => hy p hp b (fun Z hz => h Z (sub hz))

theorem short_radial_witness (lt : shortOld r < a) (le : a ≤ shortNew r)
    (root : X * Xᴴ = Real.exp a • shortRho) :
    X ∈ hull (shortLeft r ∪ shortRight r) ∧ shortJ * X = X ∧ X ∉ shortPremature r := by
  rw [short_old] at lt
  rw [short_new] at le
  have joint := (Positive.gram_rate shortRho_flat (meet_positive shortP_flat.1 shortQ_flat.1)
    r a root).mpr le
  rw [augmentedTests,image_insert_eq,image_singleton,two_gram_eq] at joint
  refine ⟨joint,?_,?_⟩
  · have jf : shortJ * (X * Xᴴ) = X * Xᴴ := by
      rw [root,shortRho,Matrix.mul_smul,Matrix.mul_smul,shortJ_idem]
    have z : (1-shortJ) * X * ((1-shortJ) * X)ᴴ = 0 := by
      rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ X Xᴴ,
        Matrix.sub_mul,Matrix.one_mul,jf,sub_self,Matrix.zero_mul]
    have u := Matrix.self_mul_conjTranspose_eq_zero.mp z
    rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at u
    exact u.symm
  · have hp : Positive.PositiveFamily {shortP} := ⟨by simpa using shortP_flat.1,isCompact_singleton⟩
    have hq : Positive.PositiveFamily {shortQ} := ⟨by simpa using shortQ_flat.1,isCompact_singleton⟩
    have pl := Positive.gram_rate shortRho_flat hp r a root
    have pr := Positive.gram_rate shortRho_flat hq r a root
    rw [augmentedTests,image_singleton] at pl pr
    rw [short_premature_eq]
    exact fun u => lt.not_ge (le_max_iff.mpr (u.imp pl.mp pr.mp))

theorem short_wrong_order_strict :
    ∃ X ∈ hull (singleSet (Real.exp shortR • shortP) ∪ singleSet (Real.exp shortR • shortQ)),
      shortJ * X = X ∧ X ∉ hull (singleSet (Real.exp shortR • shortP)) ∪
        hull (singleSet (Real.exp shortR • shortQ)) ∪ hull shortRaw := by
  obtain ⟨X,e⟩ := gram_root (shortRho_flat.1.smul (Real.exp_pos (shortNew shortR)).le)
  exact ⟨X,short_radial_witness short_strict_example le_rfl e⟩

end QuantumSpectral

#print axioms QuantumSpectral.shortLeft
#print axioms QuantumSpectral.shortRight
#print axioms QuantumSpectral.shortPremature
#print axioms QuantumSpectral.short_premature_eq
#print axioms QuantumSpectral.short_radial_witness
#print axioms QuantumSpectral.short_wrong_order_strict
