import OrbitFilter
import OrbitSpacing
import PulseRows
import LieMemoryCancellation

noncomputable section
namespace LieMemory
open Matrix NormedSpace BlockDiagMemory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {d : ℕ}

theorem normalized_direction [NeZero d] {P B : Space d} (hp : P.PosDef) (hb : B.IsHermitian) :
    ∃ Q : Space d, IsFaithfulState Q ∧ ∃ c : ℝ, direction P Q = B + c • (1 : Space d) := by
  let U := phaseField P 1
  have hu : IsUnit U := Matrix.isUnit_exp _
  have hU : Uᴴ = U := by
    have h : (cfc Real.log P).IsHermitian := cfc_predicate Real.log _
    unfold U
    rw [phaseField,one_smul]
    exact (h.smul (star_trivial (1/2:ℝ))).exp.eq
  let T := U * exp B * Uᴴ
  have ht : T.PosDef := (exp_positive hb).mul_mul_conjTranspose_same
    (Matrix.vecMul_injective_of_isUnit hu)
  have htr := ht.trace_pos
  let Q := T.trace⁻¹ • T
  have hq : IsFaithfulState Q := by
    refine ⟨ht.smul (inv_pos.mpr htr),?_⟩
    unfold Q
    rw [trace_smul,smul_eq_mul,inv_mul_cancel₀ htr.ne']
  let c := -Real.log T.trace.re
  refine ⟨Q,hq,c,?_⟩
  have tr := Complex.pos_iff.mp htr
  have he : (T.trace.re : ℂ) = T.trace := by
    apply Complex.ext
    · rfl
    exact tr.2
  have hs (r : ℝ) : exp (r • (1 : Space d)) = Real.exp r • (1 : Space d) := by
    rw [Real.exp_eq_exp_ℝ,← Algebra.algebraMap_eq_smul_one,← NormedSpace.algebraMap_exp_comm,
      Algebra.algebraMap_eq_smul_one]
  have hc : exp (B + c • (1 : Space d)) = T.trace⁻¹ • exp B := by
    unfold c
    rw [Matrix.exp_add_of_commute _ _ ((Commute.one_right B).smul_right _),hs,
      Matrix.mul_smul,Matrix.mul_one,Real.exp_neg,Real.exp_log tr.1,
      ← Complex.coe_smul,Complex.ofReal_inv,he]
  have hdir : U * exp (direction P Q) * Uᴴ = Q := by
    simpa only [pulseRow,one_smul] using pulseRow_one hp hq.1
  have eq : exp (direction P Q) = exp (B + c • (1 : Space d)) := by
    apply hu.mul_left_cancel
    apply (show IsUnit Uᴴ by rw [hU];exact hu).mul_right_cancel
    rw [hdir,hc,Matrix.mul_smul,Matrix.smul_mul]
  have hd : (direction P Q).IsHermitian := cfc_predicate Real.log _
  have hh : IsSelfAdjoint (B + c • (1 : Space d)) :=
    IsSelfAdjoint.add (show IsSelfAdjoint B from hb)
      (by rw [IsSelfAdjoint,star_smul,star_one,star_trivial])
  rw [← CFC.log_exp _ (show IsSelfAdjoint _ from hd),eq,CFC.log_exp _ hh]

theorem maximal_pair (d : ℕ) [NeZero d] : ∃ X : Fin 2 → Space d,
    (∀ i, IsFaithfulState (X i)) ∧ exponent X 0 = d*(d-1)/2 := by
  obtain ⟨s,hne,hinj⟩ := separated_levels d
  let D := edgeAxis s
  have hd : D.IsHermitian := by
    rw [IsHermitian]
    ext i j
    by_cases h : i=j
    · subst j
      simp [D,edgeAxis]
    · simp [D,edgeAxis,h,Ne.symm h]
  let P := gibbs D
  have hp : IsFaithfulState P := gibbs_faithful hd
  let B : Space d := Matrix.of (fun _ _ => (1:ℂ))
  have hb : B.IsHermitian := by rw [IsHermitian]; ext; simp [B]
  obtain ⟨Q,hq,c,hc⟩ := normalized_direction hp.1 hb
  let X : Fin 2 → Space d := ![P,Q]
  have hx0 : X 0 = P := rfl
  have hx1 : X 1 = Q := rfl
  refine ⟨X,?_,le_antisymm (exponent_ceiling _ _) ?_⟩
  · intro i
    fin_cases i
    · exact hp
    · exact hq
  let V := hull (generators X 0)
  let t (i : Fin d) := s i + logOffset D
  have eq : edgeAxis t = anchor (X 0) := by
    rw [hx0,anchor,show P = gibbs D from rfl,gibbs_log hd]
    ext i j
    by_cases h : i=j
    · subst j
      simp [edgeAxis,D,t,Matrix.smul_apply,Complex.real_smul]
    · simp [edgeAxis,D,h]
  have hz : edgeAxis t ∈ V := by
    rw [eq]
    exact hull_includes _ (Set.mem_insert _ _)
  have hy : direction P Q ∈ V := by
    have mem : direction (X 0) (X 1) ∈ V := hull_includes _ (Set.mem_insert_of_mem _ ⟨1,rfl⟩)
    rwa [hx0,hx1] at mem
  have diff (e : Edge d) : t e.val.1 - t e.val.2 = s e.val.1 - s e.val.2 := by unfold t; ring
  apply Nat.div_le_div_right
  refine edge_peak t (hull_closed _) hz hy (fun e => by rw [diff];exact hne e) ?_ ?_
  · intro i j h
    change (t i.val.1 - t i.val.2)^2 = (t j.val.1 - t j.val.2)^2 at h
    rw [diff,diff] at h
    exact hinj h
  · intro e
    have ne : e.val.1 ≠ e.val.2 := ne_of_lt e.property
    rw [hc]
    simp [B,ne]

end LieMemory
