import PinRevSpanTilt

noncomputable section
namespace PinRev
open Matrix QCert QuantumCommon BlockDiagMemory WordFixed RegularBridge AnchorLift
open PinOrd CongruentForms Real Filter Topology
open scoped MatrixOrder ComplexOrder ComplexConjugate Kronecker
set_option maxHeartbeats 1900000
variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ} {B : Sq D}
  {t δ ε H β s c : ℝ}

variable {p : ℝ}

def outside (i : D) (p δ : ℝ) (n : ℕ) : Sq (Fin n → D) :=
  Matrix.diagonal fun a => if δ * n < |(wordType a i:ℝ) - n*p| then (1:ℂ) else 0

theorem outside_proj (i : D) (p δ : ℝ) (n : ℕ) : Projector (outside i p δ n) := by
  constructor
  · rw [Matrix.IsHermitian,outside,Matrix.diagonal_conjTranspose]
    congr 1
    funext a
    split <;> simp_all
  rw [outside,diagonal_mul_diagonal]
  congr 1
  funext a
  split <;> simp_all

omit [Fintype D] in
theorem tilt_tensor (i : D) (p z : ℝ) (n : ℕ) :
    tensorPowerMat (tilt i p z) n =
      Matrix.diagonal (fun a : Fin n → D => (exp (wordType a i * z - n * log (normalizer p z)) : ℂ)) := by
  ext a b : 1
  rw [tensorPowerMat_apply,tilt]
  by_cases h : a = b
  · subst b
    simp only [diagonal_apply_eq,← Complex.ofReal_prod,← Real.exp_sum,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,wordType,← Finset.sum_filter]
  · obtain ⟨k,hk⟩ := Function.ne_iff.mp h
    rw [diagonal_apply_ne _ h]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (diagonal_apply_ne _ hk)

theorem deviation (hp : 0 ≤ p) (hl : p ≤ 1) (ht : 0 < t) (hu : t ≤ 1) (hd : 2*t ≤ δ)
    (n : ℕ) (x : ℝ) :
    (if δ*n < |x - n*p| then (1:ℝ) else 0) ≤ exp (-(t^2)*n) *
      (exp (x*t-n*log (normalizer p t)) + exp (x*(-t)-n*log (normalizer p (-t)))) := by
  split
  · rename_i h
    rw [mul_add,← exp_add,← exp_add]
    rcases lt_abs.mp h with a|b
    · have v := tilt_upper hp hl (z:=t) (by rwa [abs_of_pos ht])
      apply le_add_of_le_of_nonneg _ (exp_pos _).le
      apply one_le_exp_iff.mpr
      linarith only [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg n : (0:ℝ) ≤ n),
        mul_le_mul_of_nonneg_right hd (show 0 ≤ t*n by positivity),
        mul_le_mul_of_nonneg_left a.le ht.le]
    have v := tilt_upper hp hl (z:=-t) (by rwa [abs_neg,abs_of_pos ht])
    apply le_add_of_nonneg_of_le (exp_pos _).le
    apply one_le_exp_iff.mpr
    linarith only [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg n : (0:ℝ) ≤ n),
      mul_le_mul_of_nonneg_right hd (show 0 ≤ t*n by positivity),
      mul_le_mul_of_nonneg_left b.le ht.le]
  positivity

theorem deviation_diag (hp : 0 ≤ p) (hl : p ≤ 1) (ht : 0 < t) (hu : t ≤ 1) (hd : 2*t ≤ δ)
    (i : D) (n : ℕ) :
    outside i p δ n ≤ exp (-(t^2)*n) •
      (tensorPowerMat (tilt i p t) n + tensorPowerMat (tilt i p (-t)) n) := by
  rw [outside,tilt_tensor,tilt_tensor,diagonal_add,← Matrix.diagonal_smul,Matrix.le_iff,diagonal_sub]
  apply Matrix.PosSemidef.diagonal
  intro a
  apply sub_nonneg.mpr
  have v := deviation hp hl ht hu hd n (wordType a i)
  simp only [Pi.add_apply,Pi.smul_apply,Complex.real_smul,← Complex.ofReal_add,← Complex.ofReal_mul]
  split <;> simp_all only [ite_true,ite_false,Complex.le_def,Complex.ofReal_re,Complex.ofReal_im,
    Complex.zero_im,Complex.one_im,Complex.one_re,Complex.zero_re,and_true]

end PinRev
#print axioms PinRev.outside
#print axioms PinRev.outside_proj
#print axioms PinRev.tilt_tensor
#print axioms PinRev.deviation
#print axioms PinRev.deviation_diag