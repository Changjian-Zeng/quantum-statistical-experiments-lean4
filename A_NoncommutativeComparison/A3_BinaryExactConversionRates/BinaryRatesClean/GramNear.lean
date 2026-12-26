import GramLinear
import ProfileData

noncomputable section
namespace RayForms
open JointGrid CongruentForms Real Matrix QCert QuantumCommon
open scoped MatrixOrder ComplexOrder Kronecker

set_option maxHeartbeats 800000

variable {L J : Type} [Fintype J]

theorem gram_near [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {N b η C m M : ℝ}
    (h : Ordinary c g) (W : Packet L) [Nonempty W.D] (hm : 0 < m) (hM : 0 < M)
    (low : ∀ i, m • (1 : Sq W.D) ≤ W.val i) (high : ∀ i, W.val i ≤ M • (1 : Sq W.D))
    (ratio : 2 * M / m ≤ exp (C * N))
    (f : J → Branch W) (t : J → ℝ) (ht : ∀ i, 0 ≤ t i)
    (upper : (∑ i, t i • (f i).gram) ≤ 1)
    (err : (1 : Sq W.D) - (∑ i, t i • (f i).gram) ≤ (1 / (4 * exp (N * b))) • (1 : Sq W.D))
    (val : exp (η * N) * (∑ i, t i * (f i).val c g) ≤ symRadius c g W) :
    Near c g N b η C := by
  refine ⟨W, inferInstance, _, m, M, hm, hM, low, high, ratio, upper, err, ?_⟩
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le) val
  have ps (i : J) : (t i • (f i).gram).PosSemidef :=
    (Matrix.posSemidef_conjTranspose_mul_self (f i).U).smul (ht i)
  refine (envelope_sum (X := W) h Finset.univ ps).trans (Finset.sum_le_sum ?_)
  exact fun i _ => ((Decomp.single c g (f i)).scale h (ht i)).upper h

theorem gram_normalize {W : Packet L} (f : J → Branch W) (P : J → Sq W.D)
    (t : J → ℝ) (ht : ∀ i, 0 ≤ t i) {δ : ℝ} (hd : 0 ≤ δ)
    (norm : (∑ i, t i • P i) = 1)
    (lo : ∀ i, (-δ) • (1 : Sq W.D) ≤ (f i).gram - P i)
    (hi : ∀ i, (f i).gram - P i ≤ δ • (1 : Sq W.D)) :
    let γ := ∑ i, t i * δ
    let T := ∑ i, (t i / (1 + γ)) • (f i).gram
    T ≤ 1 ∧ (1 : Sq W.D) - T ≤ (2 * γ) • (1 : Sq W.D) := by
  intro γ T
  let S := ∑ i, t i • (f i).gram
  have hg : 0 ≤ γ := Finset.sum_nonneg fun i _ => mul_nonneg (ht i) hd
  have hp : 0 < 1 + γ := by positivity
  have e : T = (1 + γ)⁻¹ • S := by
    simp only [T, S, Finset.smul_sum, smul_smul, div_eq_inv_mul]
  have a : S - 1 ≤ γ • (1 : Sq W.D) := by
    have k := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => smul_le_smul_of_nonneg_left (hi i) (ht i))
    simpa only [smul_sub, smul_smul, ← Finset.sum_smul, Finset.sum_sub_distrib, norm] using k
  have b : (-γ) • (1 : Sq W.D) ≤ S - 1 := by
    have k := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => smul_le_smul_of_nonneg_left (lo i) (ht i))
    simpa only [smul_sub, smul_smul, mul_neg, ← Finset.sum_smul, Finset.sum_neg_distrib,
      Finset.sum_sub_distrib, norm] using k
  rw [e]
  constructor
  · have up : S ≤ (1 + γ) • (1 : Sq W.D) := by
      rw [add_smul, one_smul, add_comm]
      exact sub_le_iff_le_add.mp a
    simpa only [inv_smul_smul₀ hp.ne'] using smul_le_smul_of_nonneg_left up (inv_pos.mpr hp).le
  · have low : (1 - γ) • (1 : Sq W.D) ≤ S := by
      rw [sub_eq_add_neg, add_smul, one_smul, add_comm]
      exact le_sub_iff_add_le.mp b
    refine le_trans (sub_le_sub_left (smul_le_smul_of_nonneg_left low (inv_pos.mpr hp).le) _) ?_
    rw [smul_smul]
    nth_rw 1 [← one_smul ℝ (1 : Sq W.D)]
    rw [← sub_smul]
    refine smul_le_smul_of_nonneg_right ?_ (show (0 : Sq W.D) ≤ 1 from zero_le_one)
    rw [← div_eq_inv_mul, sub_le_comm, le_div_iff₀ hp]
    nlinarith [sq_nonneg γ]

end RayForms

#print axioms RayForms.gram_near
#print axioms RayForms.gram_normalize
