import DecisionBounds
import Mathlib.Analysis.LocallyConvex.Separation
noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {I H K : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
  [Fintype K] [DecidableEq K]

open scoped Matrix.Norms.L2Operator Pointwise

omit [DecidableEq I] in
theorem compact_tests : IsCompact (Set.range (Test.op (I := I) (H := H))) := by
  have eq : Set.range (Test.op (I := I) (H := H)) =
      {M : I → Mat H | 0 ≤ M} ∩ {M | ∑ i, M i = 1} := by
    ext M
    constructor
    · rintro ⟨T,rfl⟩
      exact ⟨fun i => (T.pos i).nonneg, T.total⟩
    · rintro ⟨hp,h⟩
      exact ⟨⟨M,fun i => Matrix.nonneg_iff_posSemidef.mp (hp i),h⟩, rfl⟩
  have hc := isCompact_pi_infinite (s := fun _ : I => Metric.closedBall (0 : Mat H) ‖(1 : Mat H)‖)
    (fun _ => isCompact_closedBall _ _)
  apply hc.of_isClosed_subset
  · rw [eq]
    exact (isClosed_le continuous_const continuous_id).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  rintro _ ⟨T,rfl⟩ i
  rw [Metric.mem_closedBall, dist_zero_right]
  exact CStarAlgebra.norm_le_norm_of_le_of_nonneg (sub_nonneg.mp (T.effect i).2.nonneg)
    (T.pos i).nonneg

omit [DecidableEq I] in
theorem compact_errors (X : I → Mat H) : IsCompact (Set.range (error X)) := by
  let f : (I → Mat H) → I → ℝ := fun T i => 1 - (T i * X i).trace.re
  have h : Continuous f := continuous_pi fun i => continuous_const.sub
    (Complex.continuous_re.comp (((show Continuous (fun T : I → Mat H => T i) from continuous_apply i).matrix_mul (continuous_const (y := X i))).matrix_trace))
  rw [show error X = f ∘ Test.op from rfl, Set.range_comp]
  exact compact_tests.image h

omit [DecidableEq I] in
theorem convex_errors (X : I → Mat H) : Convex ℝ (Set.range (error X)) := by
  rintro _ ⟨T,rfl⟩ _ ⟨S,rfl⟩ a b ha hb hab
  let M := fun i => a • T.op i + b • S.op i
  have hp (i) : (M i).PosSemidef := ((T.pos i).smul ha).add ((S.pos i).smul hb)
  have h : ∑ i, M i = 1 := by
    simp only [M, Finset.sum_add_distrib, ← Finset.smul_sum, T.total, S.total, ← add_smul,
      hab, one_smul]
  refine ⟨⟨M,hp,h⟩,?_⟩
  funext i
  simp only [error,M,Matrix.add_mul,Matrix.smul_mul,trace_add,trace_smul,
    Complex.add_re,Complex.smul_re,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith

section Region
variable {J U : Type} [Fintype J] [DecidableEq J]
def feasible (R : U → J → ℝ) := {x : J → ℝ | ∃ u, R u ≤ x}

omit [Fintype J] [DecidableEq J] in
theorem feasible_eq (R : U → J → ℝ) : feasible R = Set.Ici 0 + Set.range R := by
  ext x
  rw [Set.mem_add]
  constructor
  · rintro ⟨u,h⟩
    exact ⟨x - R u,sub_nonneg.mpr h,_,⟨u,rfl⟩,sub_add_cancel _ _⟩
  · rintro ⟨z,hz,_,⟨u,rfl⟩,rfl⟩
    exact ⟨u,le_add_of_nonneg_left hz⟩

def prior (w : J → ℝ) := (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

theorem separate_upper [Nonempty U] {R : U → J → ℝ} (hc : IsCompact (Set.range R))
    (hv : Convex ℝ (Set.range R)) {x : J → ℝ}
    (h : ∀ w, prior w → optimum (weighted w) R ≤ weighted w x) : ∃ u, R u ≤ x := by
  by_contra hn
  have hn' : x ∉ Set.Ici (0 : J → ℝ) + Set.range R := by rwa [← feasible_eq]
  obtain ⟨f,c,hx,hc'⟩ := geometric_hahn_banach_point_closed
    ((convex_Ici _).add hv) (isClosed_Ici.add_right_of_isCompact hc) hn'
  rw [← feasible_eq] at hc'
  let u := Classical.arbitrary U
  have hc0 : c < f (R u) := hc' _ ⟨u,le_rfl⟩
  have mono (v : J → ℝ) (hv' : 0 ≤ v) : 0 ≤ f v := by
    by_contra! hneg
    let a := (c - f (R u)) / f v
    have ha : 0 ≤ a := div_nonneg_of_nonpos (sub_nonpos.mpr hc0.le) hneg.le
    have he := hc' (R u + a • v) ⟨u,le_add_of_nonneg_right (smul_nonneg ha hv')⟩
    rw [map_add,map_smul,smul_eq_mul,show a * f v = _ from div_mul_cancel₀ _ hneg.ne] at he
    linarith
  let w := fun j => f (Pi.single j 1)
  have hw (i) : 0 ≤ w i := mono _ (by intro j; simp [Pi.single_apply]; split <;> norm_num)
  have rep (v) : f v = weighted w v := by
    conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show Pi.single i (v i) = (v i) • (Pi.single i (1 : ℝ) : J → ℝ) by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]
  have hp : 0 < ∑ i, w i := by
    by_contra! hle
    have z (i) : w i = 0 := le_antisymm
      ((Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)).trans hle) (hw i)
    simp only [rep, weighted, z, zero_mul, Finset.sum_const_zero] at hx hc0
    linarith
  let s := ∑ i, w i
  let p := fun i => w i / s
  have p1 : prior p := ⟨fun i => div_nonneg (hw i) hp.le, by
    unfold p
    rw [← Finset.sum_div, div_self hp.ne']⟩
  have eq (v) : weighted p v = f v / s := by
    simp only [weighted,p,rep,div_mul_eq_mul_div,Finset.sum_div]
  have low : c / s ≤ optimum (weighted p) R :=
    le_ciInf fun a => by rw [eq]; exact div_le_div_of_nonneg_right (hc' _ ⟨a,le_rfl⟩).le hp.le
  have e := low.trans (h p p1)
  rw [eq] at e
  exact (not_le.mpr hx) ((div_le_div_iff_of_pos_right hp).mp e)

end Region
end MultipleDecisions
