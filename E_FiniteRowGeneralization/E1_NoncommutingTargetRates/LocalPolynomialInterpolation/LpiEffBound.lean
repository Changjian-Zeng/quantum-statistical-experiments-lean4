import LpiEffFiber

namespace LocalPolynomialInterpolation
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms NonorthogonalBalancing SupportCompletion
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D : Type} [DecidableEq D] {u n : ℕ}

variable [Fintype D] {B : ∀ n, Sq (Fin n → D)} {g : ℕ}

theorem eff_coeff_star (B : ∀ n, Sq (Fin n → D)) (u : ℕ) :
    (effCoeff B u)ᴴ = effCoeff B u := by
  unfold effCoeff effFiber
  rw [Matrix.conjTranspose_sum,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.union_comm t s]
  split <;> simp

omit [Fintype D] in
theorem eff_term_zero (hz : ∀ j, g < j → B j = 0) (s : Finset (Fin u))
    (h : g < s.card) : localTerm B s = 0 := by
  change effLift s _ (B s.card) = _
  rw [hz _ h,eff_lift_zero]

omit [Fintype D] in
theorem eff_local_degree (hz : ∀ j, g < j → B j = 0) (u : ℕ) :
    localSum B u ∈ degreeSpace D u g := by
  apply Submodule.sum_mem
  intro s _
  by_cases h : s.card ≤ g
  · exact slotEmbed_mem s h _
  rw [eff_term_zero hz s (Nat.lt_of_not_ge h)]
  exact Submodule.zero_mem _

theorem eff_coeff_zero (hz : ∀ j, g < j → B j = 0) (q : ℕ) (hq : 2*g < q) :
    effCoeff B q = 0 := by
  unfold effCoeff effFiber
  apply Finset.sum_eq_zero
  intro s _
  apply Finset.sum_eq_zero
  intro t _
  split
  · rename_i h
    have he := Finset.card_union_le s t
    rw [h,Finset.card_univ,Fintype.card_fin] at he
    by_cases h' : g < s.card
    · rw [eff_term_zero hz s h',conjTranspose_zero,Matrix.zero_mul]
    rw [eff_term_zero hz t (by omega),Matrix.mul_zero]
  rfl

theorem eff_lift_norm (s : Finset (Fin u)) (e : Fin n ≃ s) (A : Sq (Fin n → D)) :
    ‖effLift s e A‖ ≤ ‖A‖ := by
  let R := effLift s e A
  obtain ⟨W,hW⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (sub_nonneg.mpr (bal_gram_le A _ le_rfl))
  change _ - Aᴴ * A = Wᴴ * W at hW
  have h : Rᴴ * R ≤ ((‖A‖*‖A‖:ℝ):ℂ) • (1:Sq (Fin u → D)) := by
    have he := congrArg (effLift s e) (sub_eq_iff_eq_add.mp hW)
    unfold effLift at he
    simp only [Matrix.submatrix_smul,Pi.smul_apply,slotEmbed_smul,Matrix.submatrix_add,
      Pi.add_apply,slotEmbed_add] at he
    change _ • effLift s e 1 = effLift s e (Wᴴ * W) + effLift s e (Aᴴ * A) at he
    rw [eff_lift_one,eff_lift_mul,eff_lift_mul,eff_lift_star,eff_lift_star] at he
    rw [he]
    exact le_add_of_nonneg_left (posSemidef_conjTranspose_mul_self _).nonneg
  have ht := (CStarAlgebra.norm_le_iff_le_algebraMap (Rᴴ * R)
    (mul_nonneg (norm_nonneg A) (norm_nonneg A)) (posSemidef_conjTranspose_mul_self _).nonneg).mpr
    (by simpa only [Algebra.algebraMap_eq_smul_one,Complex.coe_smul] using h)
  rw [Matrix.l2_opNorm_conjTranspose_mul_self] at ht
  change ‖R‖ ≤ _
  nlinarith [norm_nonneg A]

theorem eff_coeff_bound {M : ℝ} (h : ∀ j, ‖B j‖ ≤ M) (q : ℕ) :
    ‖effCoeff B q‖ ≤ (4:ℝ)^q * (M*M) := by
  let r := (univ : Finset (Fin q)).powerset
  have hb (s : Finset (Fin q)) : ‖localTerm B s‖ ≤ M :=
    (eff_lift_norm s (localSort s) (B s.card)).trans (h _)
  unfold effCoeff effFiber
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _s ∈ r, ∑ _t ∈ r, M*M := by
      refine Finset.sum_le_sum (fun s _ => (norm_sum_le _ _).trans ?_)
      apply Finset.sum_le_sum
      intro t _
      split
      · refine (Matrix.l2_opNorm_mul _ _).trans ?_
        rw [Matrix.l2_opNorm_conjTranspose]
        exact mul_le_mul (hb s) (hb t) (norm_nonneg _) ((norm_nonneg _).trans (hb s))
      rw [norm_zero]
      exact mul_self_nonneg _
    _ = _ := by
      simp only [r,Finset.sum_const,Finset.card_powerset,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc]
      rw [← mul_pow,show (2:ℝ)*2=4 by norm_num]

end LocalPolynomialInterpolation
