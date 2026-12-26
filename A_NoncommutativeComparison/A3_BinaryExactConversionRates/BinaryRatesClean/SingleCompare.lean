import NormalizeSum
import ArcPush

noncomputable section
namespace ArcOrder
open Matrix JointGrid QCert CongruentForms CircleRead PeakForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1600000

variable {K : Type*} [Fintype K]

theorem kraus_unit_push {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    (J : K → Matrix E D ℂ) (e : ∑ k, (J k)ᴴ * J k = 1) (k : K) :
    J k * (1 : Sq D) * (J k)ᴴ ≤ 1 := by
  have h : (J k)ᴴ * J k ≤ 1 := by
    rw [← e]
    exact Finset.single_le_sum (f := fun l => (J l)ᴴ * J l)
      (fun l _ => (Matrix.posSemidef_conjTranspose_mul_self (J l)).nonneg) (Finset.mem_univ k)
  rw [Matrix.mul_one, ← CStarAlgebra.norm_le_one_iff_of_nonneg _
    (Matrix.posSemidef_self_mul_conjTranspose (J k)).nonneg]
  have b := (CStarAlgebra.norm_le_one_iff_of_nonneg _
    (Matrix.posSemidef_conjTranspose_mul_self (J k)).nonneg).mpr h
  rw [Matrix.l2_opNorm_conjTranspose_mul_self] at b
  have u := Matrix.l2_opNorm_conjTranspose_mul_self (J k)ᴴ
  rw [conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at u
  exact u.trans_le b

theorem single_compare {L : Type} [Fintype L] (b : L) (i : PhaseLabel L)
    (X Y : Packet L) (J : K → Matrix Y.D X.D ℂ) {c : ℝ} (hc : 0 < c)
    (e : ∑ k, (J k)ᴴ * J k = 1)
    (a : ∀ l, l ≠ b → ∀ k, J k * (X.val l ^ 2)⁻¹ * (J k)ᴴ ≤ (Y.val l ^ 2)⁻¹)
    (t : X.val b ^ 2 ≤ c • ∑ k, (J k)ᴴ * (Y.val b ^ 2) * J k)
    {s : ℝ} (r : 0 < s) :
    traceValue (partner i) s (minusInput b X) ≤
      (Fintype.card X.D : ℝ) * (c * Fintype.card K) ^ s *
        traceValue (partner i) s (minusInput b Y) := by
  let T := fun k => Y.val b * J k * (X.val b)⁻¹
  have px := square_pd (X.hp b)
  have py := square_pd (Y.hp b)
  have tx := CFC.sqrt_sq _ (X.hp b).posSemidef.nonneg
  have ty := CFC.sqrt_sq _ (Y.hp b).posSemidef.nonneg
  have z := normalize_sum px py J t
  rw [tx, ty] at z
  refine single_trace_bound (read_pos (reflect i) (minusInput b X))
    (read_pos (reflect i) (minusInput b Y)) T hc z ?_ r
  intro k
  apply partner_push i (minusInput b X) (minusInput b Y) (T k)
  intro l
  change T k * minusAt b X.val l * (T k)ᴴ ≤ minusAt b Y.val l
  by_cases eq : l = b
  · rw [eq, minus_base, minus_base]
    have u := normalize_push (N := Y.val b ^ 2) px (kraus_unit_push J e k)
    rw [tx, ty, Matrix.mul_one, Matrix.mul_one] at u
    simpa only [sq, T] using u
  · rw [minus_other b _ eq, minus_other b _ eq]
    have u := normalize_push (N := Y.val b ^ 2) px (a l eq k)
    rw [tx, ty] at u
    exact u

end ArcOrder
#print axioms ArcOrder.kraus_unit_push
#print axioms ArcOrder.single_compare
