import SpcSideAux

namespace SupportCompletion
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {B J G : Type} [Fintype B] [DecidableEq B] [Fintype J] [Fintype G]

theorem side_scale_bound (U V : G → Sq B) (x y : G → J → ℂ) :
    ∃ R C : ℝ, 1 ≤ R ∧ 1 ≤ C ∧ ∀ (m : ℕ) (δ : ℝ), 0 ≤ δ →
      ‖sideMass U V (fun a => sidePower (x a) m) (fun a => sidePower (y a) m) δ‖ ≤
        δ * C * R ^ m := by
  let D (a : G) := ‖(U a)ᴴ * U a‖ + ‖(V a)ᴴ * V a‖
  let f (a : G) := max ‖star (x a) ⬝ᵥ x a‖ ‖star (y a) ⬝ᵥ y a‖
  obtain ⟨r,hr⟩ := (Set.finite_range f).bddAbove
  let R := max 1 r
  have hR : 1 ≤ R := le_max_left _ _
  have hR' : 0 ≤ R := zero_le_one.trans hR
  have hD (a : G) : 0 ≤ D a := by unfold D; positivity
  have hD' : 0 ≤ ∑ a, D a := Finset.sum_nonneg fun a _ => hD a
  refine ⟨R,1+2*(∑ a, D a),hR,by linarith,?_⟩
  intro m δ hd
  have h (a : G) :
      ‖sideDiag (U a) (V a) (sidePower (x a) m) (sidePower (y a) m)‖ ≤ D a * R ^ m := by
    have ha : f a ≤ R := (hr (Set.mem_range_self _)).trans (le_max_right _ _)
    have h1 := pow_le_pow_left₀ (norm_nonneg _) ((le_max_left _ _).trans ha) m
    have h2 := pow_le_pow_left₀ (norm_nonneg _) ((le_max_right _ _).trans ha) m
    unfold sideDiag D
    apply (norm_add_le _ _).trans
    rw [side_inner,side_inner,norm_smul,norm_smul,norm_pow,norm_pow,mul_comm _ (R^m),mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
      (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  rw [sideMass,Complex.coe_smul]
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*δ)]
  have h' := (norm_sum_le _ _).trans
    (Finset.sum_le_sum (s := univ) fun a _ => h a)
  rw [← Finset.sum_mul] at h'
  apply (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ 2*δ)).trans
  linarith [mul_nonneg hd (pow_nonneg hR' m)]

theorem side_exp_bound (R C L : ℝ) (hr : 1 ≤ R) (hc : 1 ≤ C) :
    ∃ A : ℝ, 0 < A ∧ ∀ (m : ℕ), 1 ≤ m →
      ∃ η : ℝ, Real.exp (-A*m) ≤ 1/2 ∧ Real.exp (-A*m) * C * R^m ≤ η ∧
        η ≤ 1 ∧ Real.exp (-A*m) + 4*η ≤ Real.exp (-L*m) := by
  let b := |L|+5
  let A := b+C+R
  have hb : 5 ≤ b := by unfold b; linarith [abs_nonneg L]
  have ha : 0 < A := by unfold A; linarith
  refine ⟨A,ha,?_⟩
  intro m hm
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hR : 0 ≤ R := zero_le_one.trans hr
  have hC : 0 ≤ C := zero_le_one.trans hc
  have he (s : ℝ) : s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  have hc' : C ≤ Real.exp (C*m) := (he C).trans
    (Real.exp_le_exp.mpr (le_mul_of_one_le_right hC hm'))
  have hr' : R^m ≤ Real.exp (R*m) := by
    rw [mul_comm,Real.exp_nat_mul]
    exact pow_le_pow_left₀ hR (he R) m
  have hδ : Real.exp (-A*m) ≤ Real.exp (-b*m) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by unfold A; linarith) (by positivity))
  have ht : Real.exp (-b*m) ≤ 1/2 := by
    rw [neg_mul,Real.exp_neg,← one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    nlinarith [Real.add_one_le_exp (b*m)]
  refine ⟨Real.exp (-b*m),hδ.trans ht,?_,by linarith,?_⟩
  · rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul hc' hr' (by positivity)
      (Real.exp_pos _).le) (Real.exp_pos _).le).trans
    rw [← Real.exp_add,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    unfold A
    exact le_of_eq (by ring)
  have h5 : 5 ≤ Real.exp ((b-L)*m) := by
    have hbl : 5 ≤ b-L := by unfold b; linarith [le_abs_self L]
    nlinarith [Real.add_one_le_exp ((b-L)*m)]
  calc
    _ ≤ Real.exp (-b*m) * 5 := by linarith
    _ ≤ Real.exp (-b*m) * Real.exp ((b-L)*m) :=
      mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end SupportCompletion
