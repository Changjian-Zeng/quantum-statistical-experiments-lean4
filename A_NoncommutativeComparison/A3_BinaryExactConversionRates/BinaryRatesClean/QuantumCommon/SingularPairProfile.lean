import QuantumCommon.RootProfile
import QuantumCommon.SingularPairTensor
import QuantumCommon.SingularPairMin
import QuantumCommon.EdgeProduct

/-! A single parameter is used for both factors. Tensor products
multiply the profiles pointwise, while their minima multiply exactly
when the minimizing sets intersect. This includes zero common support. -/
namespace QuantumCommon
open QCert Matrix
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1200000
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {A B : Sq I} {C D : Sq J}

theorem profile_tensor (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hc : C.PosSemidef) (hd : D.PosSemidef) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    commonProfile (A ⊗ₖ C) (B ⊗ₖ D) s = commonProfile A B s * commonProfile C D s := by
  obtain ⟨V,a,b,hv,h₁,h₂,ea,eb⟩ := exists_psd_pair ha hb
  obtain ⟨W,c,d,hw,h₃,h₄,ec,ed⟩ := exists_psd_pair hc hd
  have hac : ∀ i, 0 ≤ pairLetters a c i := fun i => mul_nonneg (h₁ i.1) (h₃ i.2)
  have hbd : ∀ i, 0 ≤ pairLetters b d i := fun i => mul_nonneg (h₂ i.1) (h₄ i.2)
  have eac : A ⊗ₖ C = diagForm (V ⊗ₖ W) (pairLetters a c) := by
    rw [ea,ec]
    exact diagForm_tensor V W a c
  have ebd : B ⊗ₖ D = diagForm (V ⊗ₖ W) (pairLetters b d) := by
    rw [eb,ed]
    exact diagForm_tensor V W b d
  have eu : colMass (V ⊗ₖ W) = pairLetters (colMass V) (colMass W) := by
    funext ij
    exact colMass_tensor V W ij.1 ij.2
  rw [profile_eq (unit_tensor hv hw) hac hbd eac ebd hs,
    profile_eq hv h₁ h₂ ea eb hs, profile_eq hw h₃ h₄ ec ed hs, eu]
  exact edge_product _ _ h₁ h₂ h₃ h₄ s

theorem profile_zero_of_root (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hz : commonRoot A B = 0) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    commonProfile A B s = 0 := by
  obtain ⟨V,a,b,hv,h₁,h₂,ea,eb⟩ := exists_psd_pair ha hb
  obtain ⟨t,_,he,_,_⟩ := pair_root_formula hv h₁ h₂ ea eb
  let p := sharedWeight (colMass V) a b
  let d := sharedRatio a b
  have hp : ∀ i, 0 ≤ p i := sharedWeight_nonneg (fun i => (colMass_pos hv i).le) a b
  have ht : pressure p d t = 0 := he.symm.trans hz
  have hz' (i : I) : p i = 0 := by
    have hu : p i * Real.exp (t * Real.log (d i)) ≤ pressure p d t :=
      Finset.single_le_sum (f := fun j => p j * Real.exp (t * Real.log (d j)))
        (fun j _ => mul_nonneg (hp j) (Real.exp_pos _).le) (Finset.mem_univ i)
    apply le_antisymm _ (hp i)
    exact le_of_not_gt fun h => (mul_pos h (Real.exp_pos _)).not_ge (hu.trans_eq ht)
  rw [profile_eq hv h₁ h₂ ea eb hs]
  change pressure p d s = 0
  simp [pressure, hz']

theorem root_tensor_exact (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hc : C.PosSemidef) (hd : D.PosSemidef) :
    commonRoot A B * commonRoot C D ≤ commonRoot (A ⊗ₖ C) (B ⊗ₖ D) ∧
    (commonRoot (A ⊗ₖ C) (B ⊗ₖ D) = commonRoot A B * commonRoot C D ↔
      ∃ s ∈ Set.Icc (0:ℝ) 1, commonProfile A B s = commonRoot A B ∧
        commonProfile C D s = commonRoot C D) := by
  have hm := profile_min (ha.kronecker hc) (hb.kronecker hd)
  refine pair_min_product (profile_nn ha hb) (profile_nn hc hd)
    (profile_min ha hb) (profile_min hc hd) ?_ (profile_zero_of_root ha hb)
    (profile_zero_of_root hc hd)
  constructor
  · obtain ⟨s,hs,he⟩ := hm.1
    exact ⟨s,hs,(profile_tensor ha hb hc hd hs).symm.trans he⟩
  · rintro _ ⟨s,hs,rfl⟩
    exact hm.2 ⟨s,hs,profile_tensor ha hb hc hd hs⟩

end QuantumCommon
