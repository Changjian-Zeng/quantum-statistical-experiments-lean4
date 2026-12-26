import QuantumSpectral.OrbitTrace
import QuantumSpectral.OrbitFlat
import QuantumSpectral.StrongSquare

noncomputable section
namespace QuantumSpectral
open Matrix Set
open scoped MatrixOrder ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem square_dot (u : ι → ℂ) :
    (star u ⬝ᵥ u).re = ∑ i, ‖u i‖^2 := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, neg_mul, sub_neg_eq_add]

theorem square_weight {P : Matrix ι ι ℂ} (hp : P.PosSemidef) (u v : ι → ℂ) :
    ‖star u ⬝ᵥ P *ᵥ v‖^2 ≤ (star u ⬝ᵥ P *ᵥ u).re * (star v ⬝ᵥ P *ᵥ v).re := by
  obtain ⟨B,e⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
  have k (x y : ι → ℂ) : star x ⬝ᵥ P *ᵥ y = star (B *ᵥ x) ⬝ᵥ (B *ᵥ y) := by
    rw [e,Matrix.star_eq_conjTranspose,← mulVec_mulVec, dotProduct_mulVec,star_mulVec]
  rw [k,k,k,square_dot,square_dot]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
  simp only [norm_mul, Pi.star_apply, norm_star]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _

theorem orbit_estimate {d : ℕ} {G : Set (Space d)} {P : Mat (Fin d × Fin d)}
    (hp : P.PosSemidef)
    (hc : P ∈ convexHull ℝ ((fun g => vecMulVec (flat g) (star (flat g))) '' G))
    (hu : ∀ g ∈ G, gᴴ * g = 1) (hm : ∀ g ∈ G, Commute P (leftMat g))
    (v : Fin d × Fin d → ℂ) :
    ‖star v ⬝ᵥ flat (1 : Space d)‖^2 ≤ (P.rank : ℝ) * (star v ⬝ᵥ P *ᵥ v).re := by
  obtain ⟨Q,eq,et⟩ := projection_trace P
  let R := 1 - P*Q
  let E := (star v ⬝ᵥ P *ᵥ v).re
  have rz : R * P = 0 := by dsimp [R]; rw [Matrix.sub_mul,eq,one_mul,sub_self]
  have e : (Rᴴ * R * P).trace.re = 0 := by rw [Matrix.mul_assoc,rz,mul_zero]; simp
  have tr : ((E • Q)*P).trace.re = (P.rank : ℝ) * E := by
    rw [Matrix.smul_mul,trace_smul,et,Complex.smul_re,smul_eq_mul,Complex.natCast_re,mul_comm]
  rw [← show _ = (P.rank : ℝ) * (star v ⬝ᵥ P *ᵥ v).re from tr]
  refine trace_face hc (Rᴴ*R) _ _ ?_ e
  rintro _ ⟨g,hg,rfl⟩
  let z := flat g
  have rt : ((Rᴴ * R) * vecMulVec z (star z)).trace = star (R *ᵥ z) ⬝ᵥ R *ᵥ z := by
    rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm,← mulVec_mulVec,
      dotProduct_mulVec,star_mulVec]
  rw [rt]
  have hn := Complex.nonneg_iff.mp (dotProduct_star_self_nonneg (R *ᵥ z))
  refine ⟨hn.1,fun hz => ?_⟩
  have hzero := dotProduct_star_self_eq_zero.mp (show star (R *ᵥ z) ⬝ᵥ R *ᵥ z = 0 from
    Complex.ext hz hn.2.symm)
  have pr : P *ᵥ (Q *ᵥ z) = z := by
    dsimp [R] at hzero
    rwa [sub_mulVec,one_mulVec,sub_eq_zero,← mulVec_mulVec,eq_comm] at hzero
  let U := leftMat g
  have unit : Uᴴ * U = 1 := by
    rw [← leftMat_star,← leftMat_mul,hu _ hg,leftMat_one]
  have act (w) : star (U *ᵥ v) ⬝ᵥ U *ᵥ w = star v ⬝ᵥ w := by
    rw [star_mulVec,← dotProduct_mulVec,mulVec_mulVec,unit,one_mulVec]
  have ez : star (U *ᵥ v) ⬝ᵥ z = star v ⬝ᵥ flat (1 : Space d) := by
    rw [← act (flat (1 : Space d))]
    simp only [U,z,leftMat_mulVec_flat,Matrix.mul_one]
  have ev : star (U *ᵥ v) ⬝ᵥ P *ᵥ (U *ᵥ v) = star v ⬝ᵥ P *ᵥ v := by
    rw [mulVec_mulVec,(hm g hg).eq,← mulVec_mulVec]
    exact act _
  have a := square_weight hp (U *ᵥ v) (Q *ᵥ z)
  rw [pr,ez,ev] at a
  rw [Matrix.smul_mul,trace_smul,Complex.smul_re,smul_eq_mul,mul_vecMulVec,trace_vecMulVec]
  have t : (star (Q *ᵥ z) ⬝ᵥ z).re = (Q *ᵥ z ⬝ᵥ star z).re := by
    rw [← Complex.conj_re (star (Q *ᵥ z) ⬝ᵥ z),← Complex.star_def,star_dotProduct,
      star_star,dotProduct_comm]
  rw [t] at a
  exact a

end QuantumSpectral
