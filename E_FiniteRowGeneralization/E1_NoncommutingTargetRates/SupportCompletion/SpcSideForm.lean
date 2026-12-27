import SpcSideLine

namespace SupportCompletion
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {B J T I : Type} [Fintype B] [DecidableEq B] [Fintype J] [DecidableEq J]
  [Fintype I] [DecidableEq I]

def sideDiag (U V : Sq B) (x y : J → ℂ) : Sq B :=
  (star x ⬝ᵥ x) • (Uᴴ * U) + (star y ⬝ᵥ y) • (Vᴴ * V)

omit [DecidableEq B] [DecidableEq J] in
theorem side_diag_pos (U V : Sq B) (x y : J → ℂ) :
    0 ≤ sideDiag U V x y := by
  unfold sideDiag
  rw [← side_line_cross,← side_line_cross]
  exact add_nonneg (Finset.sum_nonneg fun _ _ => (posSemidef_conjTranspose_mul_self _).nonneg)
    (Finset.sum_nonneg fun _ _ => (posSemidef_conjTranspose_mul_self _).nonneg)

theorem side_signs (E : T → Sq J) (Z : T → Sq B) (U V : Sq B)
    (x y : J → ℂ) (hp : star x ⬝ᵥ y = 1)
    (hu : ∀ i, U * Z i = 0 ∨ E i *ᵥ x = x) (hv : ∀ i, V * Z i = 0 ∨ E i *ᵥ y = y) :
    ∃ P N : CPMap B J, P.krausSum = sideDiag U V x y + (Uᴴ * V + Vᴴ * U) ∧
      N.krausSum = sideDiag U V x y - (Uᴴ * V + Vᴴ * U) ∧
      (∀ i, E i * P.apply (Z i) = P.apply (Z i)) ∧
      (∀ i, E i * N.apply (Z i) = N.apply (Z i)) := by
  obtain ⟨P,hP,hp'⟩ := side_realize (fun a => sideLine x U a + sideLine y V a) E Z
    (fun a i => by rw [Matrix.add_mul,Matrix.mul_add,side_line_fix _ _ _ _ (hu i),
      side_line_fix _ _ _ _ (hv i)])
  obtain ⟨N,hN,hn'⟩ := side_realize (fun a => sideLine x U a - sideLine y V a) E Z
    (fun a i => by rw [Matrix.sub_mul,Matrix.mul_sub,side_line_fix _ _ _ _ (hu i),
      side_line_fix _ _ _ _ (hv i)])
  have hy : star y ⬝ᵥ x = 1 := by rw [Matrix.star_dotProduct,hp,star_one]
  refine ⟨P,N,?_,?_,hp',hn'⟩
  · rw [hP]
    simp only [conjTranspose_add,Matrix.add_mul,Matrix.mul_add,sum_add_distrib,
      side_line_cross,hp,hy,one_smul,sideDiag]
    abel
  rw [hN]
  simp only [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,sum_sub_distrib,
    side_line_cross,hp,hy,one_smul,sideDiag]
  abel

theorem side_weights (F : Sq I) (hf : 0 ≤ F) {δ : ℝ} (hd : 0 ≤ δ)
    (hl : δ ≤ 1/2) (he : ‖1-F‖ ≤ δ) :
    0 ≤ δ • F + (1/4:ℝ) • (1-F) ∧ 0 ≤ δ • F - (1/4:ℝ) • (1-F) := by
  have h := (IsSelfAdjoint.of_nonneg (show (0:Sq I) ≤ 1 from zero_le_one)) |>.sub (IsSelfAdjoint.of_nonneg hf)
  have hf' : (1/4 : ℝ) • (1:Sq I) ≤ F := by
    have ha := trim_distance_order h he
    have hb := ha.trans (smul_le_smul_of_nonneg_right
      (hl.trans (by norm_num : (1/2:ℝ) ≤ 3/4)) zero_le_one)
    have hc := sub_le_comm.mp hb
    rwa [show (1:Sq I)-(3/4:ℝ) • 1 = (1/4:ℝ) • 1 by module] at hc
  have hs : ∀ A : Sq I, A ≤ δ • (1:Sq I) → (1/4:ℝ) • A ≤ δ • F := by
    intro A ha
    apply le_trans (smul_le_smul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 1/4))
    rw [smul_comm]
    exact smul_le_smul_of_nonneg_left hf' hd
  refine ⟨?_,sub_nonneg.mpr (hs _ (trim_distance_order h he))⟩
  have hu := hs _ (trim_distance_order h.neg (by rwa [norm_neg]))
  rw [smul_neg] at hu
  exact neg_le_iff_add_nonneg.mp hu

omit [Fintype B] [DecidableEq B] [Fintype I] in
theorem side_join (F : Sq I) (A B' : Sq B) (δ : ℝ) :
    (A+B') ⊗ₖ (δ • F + (1/4:ℝ) • (1-F)) +
      (A-B') ⊗ₖ (δ • F - (1/4:ℝ) • (1-F)) =
    ((2*δ:ℝ) • A) ⊗ₖ F + ((1/2:ℝ) • B') ⊗ₖ (1-F) := by
  ext i j
  simp only [kroneckerMap_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_ofNat]
  ring

end SupportCompletion
