import QuantumSpectral.PathSpace
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Convex.Hull

noncomputable section
namespace QuantumSpectral
open Matrix Set
open scoped MatrixOrder ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem projection_trace (P : Matrix ι ι ℂ) :
    ∃ Q : Matrix ι ι ℂ, P * Q * P = P ∧ (Q * P).trace = (P.rank : ℂ) := by
  let f := P.toLin'
  let W := LinearMap.range f
  obtain ⟨u,hu⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨v,hv⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  let Q := LinearMap.toMatrix' (u.comp v)
  have eq : Q.toLin' = u.comp v := Matrix.toLin'_toMatrix' _
  have hi (x : ι → ℂ) (hx : x ∈ W) : (P*Q).toLin' x = x := by
    rw [Matrix.toLin'_mul,eq,LinearMap.comp_apply,LinearMap.comp_apply]
    have v' : v x = (⟨x,hx⟩ : W) := DFunLike.congr_fun hv (⟨x,hx⟩ : W)
    rw [v']
    exact congrArg Subtype.val (DFunLike.congr_fun hu (⟨x,hx⟩ : W))
  refine ⟨Q,?_,?_⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul]
    exact LinearMap.ext fun x => hi (f x) (LinearMap.mem_range_self f x)
  · have hp : LinearMap.IsProj W (P*Q).toLin' := by
      refine ⟨fun x => ?_,hi⟩
      rw [Matrix.toLin'_mul]
      exact LinearMap.mem_range_self f _
    rw [Matrix.trace_mul_comm,← Matrix.trace_toLin'_eq,hp.trace]
    rfl

private theorem scalar_face {a b u v r s z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a + b = 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hr : u = 0 → z ≤ r) (hs : v = 0 → z ≤ s) (he : a*u + b*v = 0) :
    z ≤ a*r + b*s := by
  have az : a*z ≤ a*r := by
    rcases ha.eq_or_lt with e|p
    · simp [← e]
    · exact mul_le_mul_of_nonneg_left (hr (by
        by_contra e
        exact (add_pos_of_pos_of_nonneg (mul_pos p (lt_of_le_of_ne hu (Ne.symm e)))
          (mul_nonneg hb hv)).ne' he)) ha
  have bz : b*z ≤ b*s := by
    rcases hb.eq_or_lt with e|p
    · simp [← e]
    · exact mul_le_mul_of_nonneg_left (hs (by
        by_contra e
        exact (add_pos_of_nonneg_of_pos (mul_nonneg ha hu)
          (mul_pos p (lt_of_le_of_ne hv (Ne.symm e)))).ne' he)) hb
  exact calc z = a*z + b*z := by rw [← add_mul,h,one_mul]
             _ ≤ _ := add_le_add az bz

omit [DecidableEq ι] in
theorem trace_face {S : Set (Matrix ι ι ℂ)} {P : Matrix ι ι ℂ}
    (hP : P ∈ convexHull ℝ S) (A B : Matrix ι ι ℂ) (z : ℝ)
    (hh : ∀ M ∈ S, 0 ≤ (A*M).trace.re ∧
      ((A*M).trace.re = 0 → z ≤ (B*M).trace.re))
    (hp : (A*P).trace.re = 0) : z ≤ (B*P).trace.re := by
  let T : Set (Matrix ι ι ℂ) := {M | 0 ≤ (A*M).trace.re ∧
      ((A*M).trace.re = 0 → z ≤ (B*M).trace.re)}
  have ct : Convex ℝ T := by
    rintro M ⟨u,r⟩ N ⟨v,s⟩ a b ha hb h
    simp only [T,mem_ofPred_eq,Matrix.mul_add,Matrix.mul_smul,Matrix.trace_add,
      Matrix.trace_smul,Complex.add_re,Complex.smul_re,smul_eq_mul]
    exact ⟨add_nonneg (mul_nonneg ha u) (mul_nonneg hb v),scalar_face ha hb h u v r s⟩
  exact (convexHull_min (show S ⊆ T from fun _ h => hh _ h) ct hP).2 hp

end QuantumSpectral
