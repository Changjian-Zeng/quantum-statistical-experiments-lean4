import QuantumSpectral.OrbitFlat
import QuantumSpectral.PriorsCompact

/-! A minimum of the squared Frobenius norm provides one invariant
second moment for every left multiplication preserving the orbit. -/
noncomputable section
namespace QuantumSpectral
open Matrix Set
open scoped MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι]

private theorem orbit_parallelogram (P Q : Mat ι) :
    sq (P - Q) + 4 * sq ((1/2 : ℝ) • P + (1/2 : ℝ) • Q) = 2 * sq P + 2 * sq Q := by
  rw [← smul_add]
  simp only [sq, conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    trace_smul, Complex.smul_re, smul_eq_mul, conjTranspose_add, conjTranspose_sub,
    Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    trace_add, trace_sub, Complex.add_re, Complex.sub_re]
  ring

private theorem orbit_unique {S : Set (Mat ι)} (hS : Convex ℝ S)
    {P Q : Mat ι} (hp : P ∈ S) (hq : Q ∈ S)
    (hmin : IsMinOn sq S P) (he : sq Q = sq P) : P = Q := by
  have hm : sq P ≤ sq ((1/2 : ℝ) • P + (1/2 : ℝ) • Q) := hmin (hS hp hq (show (0 : ℝ) ≤ 1/2 by norm_num)
    (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num))
  have hh := Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self (P-Q)).trace_nonneg
  have hn : 0 ≤ sq (P-Q) := hh.1
  have hz : sq (P-Q) = 0 := by linarith only [hn, hm, he, orbit_parallelogram P Q]
  exact sub_eq_zero.mp (trace_conjTranspose_mul_self_eq_zero_iff.mp (Complex.ext hz hh.2.symm))

private theorem orbit_sq [DecidableEq ι] (U P : Mat ι) (hu : Uᴴ * U = 1) : sq (U * P * Uᴴ) = sq P := by
  unfold sq
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ Uᴴ U, hu, Matrix.mul_one,
    trace_mul_cycle, ← Matrix.mul_assoc, hu, Matrix.one_mul]

variable {d : ℕ} {G : Set (Space d)}

theorem orbit_mean (hc : IsCompact G) (hn : G.Nonempty)
    (hm : ∀ g ∈ G, ∀ h ∈ G, g * h ∈ G) (hu : ∀ g ∈ G, gᴴ * g = 1) :
    ∃ P : Mat (Fin d × Fin d), P.PosSemidef ∧
      P ∈ convexHull ℝ ((fun g => vecMulVec (flat g) (star (flat g))) '' G) ∧
      ∀ g ∈ G, Commute P (leftMat g) := by
  let R := fun g : Space d => vecMulVec (flat g) (star (flat g))
  let S := convexHull ℝ (R '' G)
  have rc : Continuous R := by
    apply continuous_matrix
    intro i j
    change Continuous fun g : Space d => g i.1 i.2 * star (g j.1 j.2)
    fun_prop
  have sc : Continuous (sq (ι := Fin d × Fin d)) :=
    Complex.continuous_re.comp ((continuous_id.matrix_conjTranspose.mul continuous_id).matrix_trace)
  have ne : S.Nonempty := (hn.image R).mono (subset_convexHull ℝ _)
  obtain ⟨P, hp, hmin⟩ := (compact_hull (hc.image rc)).exists_isMinOn ne sc.continuousOn
  have cv : Convex ℝ S := convex_convexHull ℝ _
  refine ⟨P, ?_, hp, ?_⟩
  · have ps : Convex ℝ {A : Mat (Fin d × Fin d) | A.PosSemidef} :=
      fun _ hx _ hy _ _ ha hb _ => (PosSemidef.smul hx ha).add (PosSemidef.smul hy hb)
    exact convexHull_min (by rintro _ ⟨g, _, rfl⟩; exact posSemidef_vecMulVec_self_star (flat g))
      ps hp
  intro g hg
  let U := leftMat g
  have unit : Uᴴ * U = 1 := by
    rw [show U = leftMat g from rfl, ← leftMat_star, ← leftMat_mul, hu g hg, leftMat_one]
  have inv : U * P * Uᴴ ∈ S := by
    have pre : Convex ℝ {X | U * X * Uᴴ ∈ S} := by
      intro X hx Y hy a b ha hb he
      change U * (a • X + b • Y) * Uᴴ ∈ S
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.smul_mul]
      exact cv hx hy ha hb he
    apply convexHull_min _ pre hp
    rintro _ ⟨h, hh, rfl⟩
    change U * vecMulVec (flat h) (star (flat h)) * Uᴴ ∈ S
    rw [mul_vecMulVec, vecMulVec_mul, ← star_mulVec, show U = leftMat g from rfl,
      leftMat_mulVec_flat]
    exact subset_convexHull ℝ _ (mem_image_of_mem R (hm g hg h hh))
  have eq := orbit_unique cv hp inv hmin (orbit_sq U P unit)
  change P * U = U * P
  exact (congrArg (· * U) eq).trans (by rw [Matrix.mul_assoc, unit, Matrix.mul_one])

end QuantumSpectral
