import PinOrdLimitTypical
import PinOrdLimitRange

noncomputable section
namespace PinOrd
open Matrix QuantumCommon QCert MeasureTheory Topology Filter Set
open scoped Matrix.Norms.Frobenius ComplexConjugate
set_option maxHeartbeats 1800000

open BlockDiagMemory CongruentForms
open scoped MatrixOrder ComplexOrder Kronecker
variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

theorem spectral_inv (U : Rot D) {b : D → ℝ} (h : ∀ i, 0 < b i) :
    (spectral U b)⁻¹ = spectral U (fun i => (b i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [spectral_mul,← spectral_one U]
  congr 1
  exact funext fun i => mul_inv_cancel₀ (h i).ne'

theorem spectral_conjugate (U : Rot D) (b : D → ℝ) :
    (spectral U b)ᵀ = U.val.map (starRingEnd ℂ) * Matrix.diagonal (fun i => (b i:ℂ)) *
      (U.val.map (starRingEnd ℂ))ᴴ := by
  have t : (spectral U b)ᵀ = (spectral U b).map (starRingEnd ℂ) := by
    change _ = (spectral U b).map star
    rw [← Matrix.conjTranspose_transpose,(spectral_hermitian _ _).eq]
  rw [t,spectral,Matrix.map_mul,Matrix.map_mul,Matrix.diagonal_map (map_zero (starRingEnd ℂ)),
    Matrix.conjTranspose_map (starRingEnd ℂ) (fun _ => rfl)]
  simp only [Complex.conj_ofReal]

theorem commute_phase {I : Type} [Fintype I] [DecidableEq I]
    {V : Sq I} {d : I → ℂ} (h : Commute V (Matrix.diagonal d))
    {i j : I} (x : V i j ≠ 0) : d i = d j := by
  have f := congrArg (fun M : Sq I => M i j) h.eq
  change (V * Matrix.diagonal d) i j = (Matrix.diagonal d * V) i j at f
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm] at f
  exact mul_right_cancel₀ x f.symm

theorem commute_ratio (V : Sq ((Fin n → D) × (Fin n → D)))
    (v : ∀ U : Rot D, Commute V (pairRep n U))
    {b : D → ℝ} (p : ∀ i, 0 < b i) :
    Commute V (Matrix.diagonal fun i =>
      ((likelihood b n i.1:ℂ) * ((likelihood b n i.2)⁻¹:ℝ))) := by
  unfold Commute SemiconjBy
  ext i j : 1
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm]
  by_cases x : V i j = 0
  · simp [x]
  have h := Complex.isPrimitiveRoot_exp (2*n+1) (by omega)
  have hz := Complex.norm_eq_one_of_pow_eq_one h.pow_eq_one (by omega)
  have k (l : D) : wordType i.1 l + wordType j.2 l = wordType j.1 l + wordType i.2 l := by
    have u := v (phase l hz)
    rw [pair_phase] at u
    have t := pair_difference h (label_count i.1 l) (label_count i.2 l)
      (label_count j.1 l) (label_count j.2 l) (commute_phase u x)
    omega
  have r : likelihood b n i.1 * (likelihood b n i.2)⁻¹ =
      likelihood b n j.1 * (likelihood b n j.2)⁻¹ := by
    rw [← div_eq_mul_inv,← div_eq_mul_inv]
    have m (a : Fin n → D) : 0 < likelihood b n a := Finset.prod_pos fun _ _ => p _
    rw [div_eq_div_iff (m _).ne' (m _).ne']
    simp only [likelihood,word_prod b,← Finset.prod_mul_distrib,← pow_add,k]
  rw [← Complex.ofReal_mul,← Complex.ofReal_mul,r]

theorem modular_commute (V : Sq ((Fin n → D) × (Fin n → D)))
    (v : ∀ U : Rot D, Commute V (pairRep n U)) {B : Sq D} (h : B.PosDef) :
    Commute V (tensorPowerMat B n ⊗ₖ ((tensorPowerMat B n)⁻¹)ᵀ) := by
  let U : Rot D := h.1.eigenvectorUnitary
  let b := h.1.eigenvalues
  have e : B = spectral U b := h.1.spectral_theorem
  have p : ∀ i, 0 < likelihood b n i := fun _ => Finset.prod_pos fun _ _ => h.eigenvalues_pos _
  rw [e,power_spectral,spectral_inv _ p,spectral_conjugate,spectral,Matrix.mul_kronecker_mul,
    Matrix.mul_kronecker_mul,diagonal_kronecker_diagonal,← conjTranspose_kronecker]
  exact ((v U).mul_right (commute_ratio V v h.eigenvalues_pos)).mul_right
    (by change Commute V (pairRep n U)ᴴ; rw [← pair_inv]; exact v _)

end PinOrd
#print axioms PinOrd.spectral_inv
#print axioms PinOrd.spectral_conjugate
#print axioms PinOrd.commute_phase
#print axioms PinOrd.commute_ratio
#print axioms PinOrd.modular_commute
