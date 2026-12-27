import LpiEffMode

namespace LocalPolynomialInterpolation
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms NonorthogonalBalancing SupportCompletion
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D : Type} [DecidableEq D] {u n : ℕ}

variable [Fintype D] {B : ∀ n, Sq (Fin n → D)} {Q : Sq D} {g : ℕ}

theorem eff_coeff_exp {a : ℝ} (hg : g ≤ a)
    (hz : ∀ j, g < j → B j = 0) (hn : ∀ j, ‖B j‖ ≤ Real.exp a) (q : ℕ) :
    ‖effCoeff B q‖ ≤ Real.exp (10*a) := by
  by_cases hq : 2*g < q
  · rw [eff_coeff_zero hz _ hq,norm_zero]
    exact (Real.exp_pos _).le
  have hq' : (q : ℝ) ≤ 2 * (g : ℝ) := by exact_mod_cast Nat.le_of_not_gt hq
  refine (eff_coeff_bound hn q).trans ?_
  have h : (4:ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp 4]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h q)
    (by positivity : 0 ≤ Real.exp a * Real.exp a)).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith

theorem eff_expansion (hs : ∀ j, SlotSymm (B j)) (hi : B 0 = 1)
    (hz : ∀ j, g < j → B j = 0) (u : ℕ) :
    (localSum B u)ᴴ * localSum B u - 1 =
      ∑ s : Finset (Fin u) with 0 < s.card ∧ s.card ≤ 2*g, localTerm (effCoeff B) s := by
  rw [← eff_coeff_sum hs]
  have h0 := eff_term_empty (u := u) (eff_coeff_initial hi)
  have he := Finset.sum_erase_add _ (localTerm (effCoeff B)) (mem_univ (∅:Finset (Fin u)))
  rw [h0] at he
  rw [localSum,← he,add_sub_cancel_right]
  symm
  apply Finset.sum_subset
  · intro s hs'
    exact Finset.mem_erase.mpr ⟨Finset.card_pos.mp (Finset.mem_filter.mp hs').2.1 |>.ne_empty,
      mem_univ _⟩
  intro s h h'
  apply eff_term_zero (eff_coeff_zero hz)
  exact Nat.lt_of_not_ge fun le => h' (Finset.mem_filter.mpr ⟨mem_univ s,
    Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp h).1),le⟩)

theorem effect_expansion {L : ℝ} {l : ℕ} (hg : (g:ℝ) ≤ L * (l+1))
    (hs : ∀ j, SlotSymm (B j)) (hi : B 0 = 1) (hz : ∀ j, g < j → B j = 0)
    (hn : ∀ j, ‖B j‖ ≤ Real.exp (L * (l+1))) (hq : Q*Q=Q) (ha : Qᴴ = Q)
    (hB : ∀ n, Tens n Q * B n = B n ∧ B n * Tens n Q = B n) :
    ∃ A : ∀ n, Sq (Fin n → D),
      ((2*g:ℕ):ℝ) ≤ (10*L)*(l+1) ∧
      (∀ q, SlotSymm (A q) ∧ (A q)ᴴ = A q ∧ Tens q Q * A q = A q ∧ A q * Tens q Q = A q ∧
        ‖A q‖ ≤ Real.exp ((10*L)*(l+1))) ∧
      (∀ q, 2*g < q → A q = 0) ∧
      ∀ u : ℕ, localSum B u ∈ degreeSpace D u g ∧
        (localSum B u)ᴴ * localSum B u - 1 ∈ degreeSpace D u (2*g) ∧
        (localSum B u)ᴴ * localSum B u - 1 =
          ∑ s : Finset (Fin u) with 0 < s.card ∧ s.card ≤ 2*g, localTerm A s := by
  refine ⟨effCoeff B,?_,?_,eff_coeff_zero hz,fun u =>
    ⟨eff_local_degree hz u,?_,eff_expansion hs hi hz u⟩⟩
  · push_cast
    linarith [Nat.cast_nonneg (α := ℝ) g]
  · intro q
    obtain ⟨hl,hr⟩ := eff_coeff_fix hq ha hB q
    refine ⟨eff_coeff_symm hs q,eff_coeff_star B q,hl,hr,?_⟩
    rw [mul_assoc]
    exact eff_coeff_exp hg hz hn q
  rw [eff_expansion hs hi hz]
  apply Submodule.sum_mem
  intro s h
  exact slotEmbed_mem s (Finset.mem_filter.mp h).2.2 _

end LocalPolynomialInterpolation
