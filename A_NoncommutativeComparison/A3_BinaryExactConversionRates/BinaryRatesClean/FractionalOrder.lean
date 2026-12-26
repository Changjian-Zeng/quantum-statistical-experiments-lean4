import ChannelRate
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
noncomputable section
namespace WindowBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 3000000
open scoped Matrix.Norms.L2Operator
open MeasureTheory
variable {I U L : Type} [Fintype I] [DecidableEq I] [Fintype U] [Fintype L]
    {P : U → Sq I} {Q : L → Sq I} {x : U → ℝ} {y : L → ℝ}

structure ProjectionFamily (P : U → Sq I) : Prop where
  herm : ∀ i, (P i)ᴴ = P i
  idem : ∀ i, P i * P i = P i
  orth : ∀ i j, i ≠ j → P i * P j = 0
  total : ∑ i, P i = 1

theorem spectral_mul (p : ProjectionFamily P) (x y : U → ℝ) :
    binEval P x * binEval P y = binEval P (fun i => x i * y i) := by
  classical
  rw [binEval,Matrix.sum_mul,binEval,binEval]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_sum,Finset.sum_eq_single i,Matrix.smul_mul,Matrix.mul_smul,p.idem,smul_smul]
  · intro j _ ne
    rw [Matrix.smul_mul,Matrix.mul_smul,p.orth i j ne.symm,smul_zero,smul_zero]
  · simp

omit [DecidableEq I] in
theorem inverse_square {q : Sq I} (hq : q.PosSemidef) (Z : Sq I) {v : ℝ} (hv : 0 < v) :
    Zᴴ*q + q*Z ≤ v⁻¹ • q + Zᴴ*(v • q)*Z := by
  classical
  have e := (hq.conjTranspose_mul_mul_same ((1 : Sq I) - v • Z)).smul (inv_pos.mpr hv).le
  rw [conjTranspose_sub,conjTranspose_one,conjTranspose_smul,star_trivial,
    Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,smul_sub,smul_sub,smul_sub,
    inv_smul_smul₀ hv.ne', inv_smul_smul₀ hv.ne',inv_smul_smul₀ hv.ne',Matrix.mul_smul] at e
  rw [Matrix.mul_smul,Matrix.smul_mul]
  apply Matrix.le_iff.mpr
  convert e using 1
  abel

theorem inverse_order (p : ProjectionFamily P) (hq : ∀ j, (Q j).PosSemidef)
    (qt : ∑ j, Q j = 1) (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j)
    (h : binEval Q y ≤ binEval P x) :
    binEval P (fun i => (x i)⁻¹) ≤ binEval Q (fun j => (y j)⁻¹) := by
  let Z := binEval P (fun i => (x i)⁻¹)
  have zh : Zᴴ = Z := by simp [Z,binEval,conjTranspose_sum,p.herm]
  have eq : binEval P x * Z = 1 := by
    dsimp only [Z]
    rw [spectral_mul p]
    simpa [binEval,fun i => mul_inv_cancel₀ (hx i).ne'] using p.total
  have a := Finset.sum_le_sum (s := Finset.univ) fun j _ => inverse_square (hq j) Z (hy j)
  rw [Finset.sum_add_distrib,← Matrix.mul_sum,← Matrix.sum_mul,qt,Matrix.mul_one,
    Matrix.one_mul,Finset.sum_add_distrib,← Matrix.sum_mul,← Matrix.mul_sum,zh] at a
  have b := (Matrix.le_iff.mp h).conjTranspose_mul_mul_same Z
  rw [zh, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc Z (binEval P x),eq,Matrix.mul_one] at b
  have d := add_le_add_right (Matrix.le_iff.mpr b) (binEval Q (fun j => (y j)⁻¹))
  change Z + Z ≤ binEval Q (fun j => (y j)⁻¹) + Z * binEval Q y * Z at a
  exact le_of_add_le_add_right (a.trans d)

theorem fractional_order (p : ProjectionFamily P) (hq : ∀ j, (Q j).PosSemidef)
    (qt : ∑ j, Q j = 1) (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j)
    (h : binEval Q y ≤ binEval P x) {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    binEval Q (fun j => (y j)^z) ≤ binEval P (fun i => (x i)^z) := by
  obtain ⟨μ,hμ⟩ := exists_measure_rpow_eq_integral_rpowIntegrand₀₁ hz
  have integ {V : Type} [Fintype V] (R : V → Sq I) (v : V → ℝ) (hv : ∀ i, 0 < v i) :
      IntegrableOn (fun t => binEval R (fun i => rpowIntegrand₀₁ z t (v i))) (Set.Ioi 0) μ ∧
      (∫ t in Set.Ioi (0:ℝ), binEval R (fun i => rpowIntegrand₀₁ z t (v i)) ∂μ) =
        binEval R (fun i => (v i)^z) := by
    have k (i : V) (_ : i ∈ Finset.univ) := (hμ (v i) (hv i).le).1.smul_const (R i)
    refine ⟨integrable_finsetSum _ k,?_⟩
    unfold binEval
    rw [integral_finsetSum _ k]
    exact Finset.sum_congr rfl fun i _ => by rw [integral_smul_const,← (hμ _ (hv i).le).2]
  obtain ⟨a,b⟩ := integ P x hx
  obtain ⟨c,d⟩ := integ Q y hy
  rw [← b,← d]
  apply integral_mono_ae c a
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have tp : 0 < t := ht
  have e : binEval Q (fun j => t+y j) ≤ binEval P (fun i => t+x i) := by
    simpa [binEval_affine,qt,p.total] using
      (show binEval Q (fun j => t+1*y j) ≤ binEval P (fun i => t+1*x i) by
        rw [binEval_affine, binEval_affine, qt,p.total,one_smul,one_smul]
        exact add_le_add_right h _)
  have k := inverse_order p hq qt (fun i => add_pos tp (hx i)) (fun j => add_pos tp (hy j)) e
  have form {V : Type} [Fintype V] (R : V → Sq I) (v : V → ℝ) (hR : ∑ i, R i = 1) :
      binEval R (fun i => rpowIntegrand₀₁ z t (v i)) =
        t^z • (t⁻¹ • (1:Sq I) - binEval R (fun i => (t+v i)⁻¹)) := by
    simp only [binEval,rpowIntegrand₀₁,mul_smul, sub_smul]
    rw [← Finset.smul_sum,Finset.sum_sub_distrib,← Finset.smul_sum,hR]
  rw [form Q y qt,form P x p.total]
  exact smul_le_smul_of_nonneg_left (sub_le_sub_left k _) (rpow_nonneg tp.le _)

end WindowBridge
#print axioms WindowBridge.ProjectionFamily
#print axioms WindowBridge.spectral_mul
#print axioms WindowBridge.inverse_square
#print axioms WindowBridge.inverse_order
#print axioms WindowBridge.fractional_order
