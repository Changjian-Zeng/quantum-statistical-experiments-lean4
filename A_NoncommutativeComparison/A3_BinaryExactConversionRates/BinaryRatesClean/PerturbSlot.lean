import PerturbBase

noncomputable section
namespace NearForms
open Matrix QCert QuantumCommon BlockDiagMemory RayForms
open scoped MatrixOrder ComplexOrder

set_option maxHeartbeats 1100000

variable {D : Type} [Fintype D] [DecidableEq D]

theorem perturb_shift {A : Sq D} (ha : A.PosSemidef) (H : Sq D) (δ : ℝ) :
    δ • ((1 + H) * A * (1 + H)ᴴ - A) ≤
      δ ^ 2 • A + (1 + δ) • (H * A * Hᴴ) := by
  have p := ha.mul_mul_conjTranspose_same (δ • (1 : Sq D) - H)
  have e : (δ • (1 : Sq D) - H) * A * (δ • (1 : Sq D) - H)ᴴ =
      δ ^ 2 • A + (1 + δ) • (H * A * Hᴴ) - δ • ((1 + H) * A * (1 + H)ᴴ - A) := by
    simp only [conjTranspose_sub, conjTranspose_add, conjTranspose_one, conjTranspose_smul,
      star_trivial, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    module
  exact Matrix.le_iff.mpr (e ▸ p)

theorem perturb_tail {u : D → ℂ} (hu : star u ⬝ᵥ u = 1) (z : ℂ) :
    (z • (1 - effect u)) * (z • (1 - effect u))ᴴ ≤ ‖z‖ ^ 2 • (1 : Sq D) := by
  have ph : (effect u)ᴴ = effect u := (vecProj_isHermitian u).eq
  have pp : effect u * effect u = effect u := by
    rw [effect, vecMulVec_mul_vecMulVec, hu, one_smul]
  have p : 0 ≤ effect u := by
    simpa only [ph, pp] using (Matrix.posSemidef_conjTranspose_mul_self (effect u)).nonneg
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.coe_smul, conjTranspose_sub,
    conjTranspose_one, ph, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    pp, sub_self, sub_zero]
  exact smul_le_smul_of_nonneg_left (sub_le_self _ p) (sq_nonneg _)

theorem perturb_relative {A H : Sq D} {m M η δ : ℝ}
    (hm : 0 < m) (hM : 0 < M) (ep : 0 < Real.exp η - 1)
    (dp : 0 < δ) (du : δ ≤ 1) (dm : δ * (3 * M) ≤ (Real.exp η - 1) * m)
    (lo : m • (1 : Sq D) ≤ A) (hi : A ≤ M • (1 : Sq D))
    (tail : H * Hᴴ ≤ δ ^ 2 • (1 : Sq D)) :
    (1 + H) * A * (1 + H)ᴴ ≤ Real.exp η • A := by
  have pa : A.PosSemidef := by
    simpa only [sub_add_cancel] using
      (Matrix.le_iff.mp lo).add (Matrix.PosSemidef.one.smul hm.le)
  have idp : (0 : Sq D) ≤ 1 := zero_le_one
  have bd : H * A * Hᴴ ≤ M • (δ ^ 2 • (1 : Sq D)) := by
    have k := (Matrix.le_iff.mp hi).mul_mul_conjTranspose_same H
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.le_iff, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul] at k
    exact k.trans (smul_le_smul_of_nonneg_left tail hM.le)
  have q := (perturb_shift pa H δ).trans (add_le_add
    (smul_le_smul_of_nonneg_left hi (sq_nonneg δ))
    (smul_le_smul_of_nonneg_left bd (show 0 ≤ 1 + δ by positivity)))
  have sc : δ ^ 2 * M + (1 + δ) * (M * δ ^ 2) ≤ δ * ((Real.exp η - 1) * m) := by
    calc
      _ ≤ δ ^ 2 * M + (1 + 1) * (M * δ ^ 2) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right (add_le_add le_rfl du) (by positivity))
      _ = δ * (δ * (3 * M)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left dm dp.le
  have k : δ • ((1 + H) * A * (1 + H)ᴴ - A) ≤ δ • ((Real.exp η - 1) • A) := by
    refine q.trans (le_trans ?_ (smul_le_smul_of_nonneg_left
      (smul_le_smul_of_nonneg_left lo ep.le) dp.le))
    rw [smul_smul, smul_smul M, smul_smul (1 + δ), ← add_smul, smul_smul (Real.exp η - 1),
      smul_smul]
    exact smul_le_smul_of_nonneg_right sc idp
  have r := smul_le_smul_of_nonneg_left k (inv_pos.mpr dp).le
  rw [inv_smul_smul₀ dp.ne', inv_smul_smul₀ dp.ne', sub_smul, one_smul,
    sub_le_sub_iff_right] at r
  exact r

theorem perturb_slot {m M η : ℝ} (hm : 0 < m) (hM : 0 < M) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {D : Type} [Fintype D] [DecidableEq D] {A : Sq D} {u : D → ℂ},
      star u ⬝ᵥ u = 1 → m • (1 : Sq D) ≤ A → A ≤ M • (1 : Sq D) →
      ∀ z : ℂ, ‖z - 1‖ < δ →
        (effect u + z • (1 - effect u)) * A * (effect u + z • (1 - effect u))ᴴ ≤
          Real.exp η • A := by
  have ep : 0 < Real.exp η - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hη)
  let δ := min 1 ((Real.exp η - 1) * m / (3 * M))
  have dp : 0 < δ := lt_min zero_lt_one (by positivity)
  have du : δ ≤ 1 := min_le_left _ _
  have dm : δ * (3 * M) ≤ (Real.exp η - 1) * m :=
    (le_div_iff₀ (by positivity : 0 < 3 * M)).mp (min_le_right _ _)
  refine ⟨δ, dp, ?_⟩
  intro E f d A u hu lo hi z hz
  let H := (z - 1) • (1 - effect u)
  have idp : (0 : Sq E) ≤ 1 := zero_le_one
  have tail : H * Hᴴ ≤ δ ^ 2 • (1 : Sq E) :=
    (perturb_tail hu (z - 1)).trans
      (smul_le_smul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz.le 2) idp)
  have e : effect u + z • (1 - effect u) = 1 + H := by
    unfold H
    rw [sub_smul, one_smul]
    abel
  rw [e]
  exact perturb_relative hm hM ep dp du dm lo hi tail

end NearForms

#print axioms NearForms.perturb_shift
#print axioms NearForms.perturb_tail
#print axioms NearForms.perturb_relative
#print axioms NearForms.perturb_slot
