import QuantumCommon.MeanTrace
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! A positive map preserves the test block along one operator path.
All terms on that path use the same positive resolution. -/
namespace QuantumCommon
open QCert Matrix Real
open scoped ComplexOrder
set_option maxHeartbeats 1000000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A B V M : Sq I} {a b : I → ℝ} {s t : ℝ}

theorem mean_scale_block {P : Sq J} (hp : P.PosSemidef) (x y : ℝ) :
    (fromBlocks (((x*x:ℝ):ℂ) • P) (((x*y:ℝ):ℂ) • P)
      (((x*y:ℝ):ℂ) • P) (((y*y:ℝ):ℂ) • P)).PosSemidef := by
  let U := fromRows ((x:ℂ) • (1 : Sq J)) ((y:ℂ) • (1 : Sq J))
  have h := hp.mul_mul_conjTranspose_same U
  unfold U at h
  rw [fromRows_mul,conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromRows_mul_fromCols] at h
  simpa only [Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,conjTranspose_smul,
    Complex.star_def,Complex.conj_ofReal,conjTranspose_one,smul_smul,
    Complex.ofReal_mul,mul_comm (y:ℂ) (x:ℂ)] using h

theorem mean_edge_block {P : Sq J} (hp : P.PosSemidef) (x y s t : ℝ) :
    (fromBlocks ((edgeSeg x y s:ℂ) • P) ((edgeSeg x y ((s+t)/2):ℂ) • P)
      ((edgeSeg x y ((s+t)/2):ℂ) • P) ((edgeSeg x y t:ℂ) • P)).PosSemidef := by
  by_cases h : 0 < x ∧ 0 < y
  · let f := fun u : ℝ => √x * exp ((u/2)*log (y/x))
    have e (u v : ℝ) : f u * f v = edgeSeg x y ((u+v)/2) := by
      rw [edgeSeg,ite_eq_left h]
      unfold f
      rw [mul_mul_mul_comm,Real.mul_self_sqrt h.1.le,← Real.exp_add]
      congr 2
      ring
    have q := mean_scale_block hp (f s) (f t)
    rwa [e,e,e,show (s+s)/2 = s by ring,show (t+t)/2 = t by ring] at q
  · simpa [edgeSeg,h] using (PosSemidef.zero : (0 : Sq (J ⊕ J)).PosSemidef)

theorem mean_field_decompose (V : Sq I) (a : I → ℝ) :
    pairField V a = ∑ i : I, (a i : ℂ) •
      pairField V (fun j => if j=i then 1 else 0) := by
  have h : diagonal (fun i => (a i : ℂ)) =
      ∑ i : I, (a i : ℂ) • diagonal (fun j => (((if j=i then 1 else 0):ℝ):ℂ)) := by
    ext k j
    by_cases hk : k = j
    · subst j
      simp [Matrix.sum_apply,apply_ite Complex.ofReal]
    · simp [Matrix.sum_apply,diagonal_apply_ne _ hk]
  unfold pairField
  rw [h]
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_smul]

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem mean_block_sum (A B C : I → Sq J) :
    (∑ i, fromBlocks (A i) (B i) (B i) (C i)) =
      fromBlocks (∑ i, A i) (∑ i, B i) (∑ i, B i) (∑ i, C i) := by
  ext (i|i) (j|j) <;> simp [Matrix.sum_apply]

theorem operatorPath_transfer (T : Sq I →ₗ[ℂ] Sq J)
    (hp : ∀ X, X.PosSemidef → (T X).PosSemidef)
    (V : Sq I) (a b : I → ℝ) (s t : ℝ) :
    (fromBlocks (T (operatorPath V a b s)) (T (operatorPath V a b ((s+t)/2)))
      (T (operatorPath V a b ((s+t)/2))) (T (operatorPath V a b t))).PosSemidef := by
  unfold operatorPath
  rw [mean_field_decompose V (fun i => edgeSeg (a i) (b i) s),
    mean_field_decompose V (fun i => edgeSeg (a i) (b i) ((s+t)/2)),
    mean_field_decompose V (fun i => edgeSeg (a i) (b i) t)]
  simp only [map_sum,map_smul]
  rw [← mean_block_sum]
  apply posSemidef_sum
  intro i _
  apply mean_edge_block
  apply hp
  apply pairField_psd
  intro j
  split <;> norm_num

end QuantumCommon
