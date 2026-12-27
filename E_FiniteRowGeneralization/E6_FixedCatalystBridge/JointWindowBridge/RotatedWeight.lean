import WeightLimit

noncomputable section
namespace LieMemory
open Matrix MeasureTheory Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
variable {d : ℕ}

theorem rotateLine_order {A B : Space d} (h : A ≤ B) (U : Space d) :
    Uᴴ * A * U ≤ Uᴴ * B * U := by
  have h' := (Matrix.le_iff.mp h).conjTranspose_mul_mul_same U
  rwa [Matrix.mul_sub,Matrix.sub_mul,← Matrix.le_iff] at h'

theorem rotateLine_scalar (r : ℝ) {U : Space d} (hu : U ∈ unitaryGroup (Fin d) ℂ) :
    Uᴴ * (r • (1 : Space d)) * U = r • (1 : Space d) := by
  have e : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hu
  rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,e]

section
variable (S : LineData d) (K : Set ℝ) (V : ℝ → Space d) (hk : IsCompact K)
  (hc : ContinuousOn V K) (hu : ∀ u ∈ K, V u ∈ unitaryGroup (Fin d) ℂ)

open Classical in
def rotateLine : LineData d where
  P u := if u ∈ K then (V u)ᴴ * S.P u * V u else 1
  a := min 1 S.a
  b := max 1 S.b
  hm := by
    let g := K.piecewise V (fun _ => (1 : Space d))
    have mg : Measurable g := hc.measurable_piecewise continuousOn_const hk.isClosed.measurableSet
    have he : (fun u => if u ∈ K then (V u)ᴴ * S.P u * V u else 1) =
        (fun u => if u ∈ K then star (g u) * S.P u * g u else 1) := by
      funext u
      by_cases h : u ∈ K
      · simp only [g,ite_eq_left h,Set.piecewise_eq_of_mem K V _ h,Matrix.star_eq_conjTranspose]
      · simp [h]
    rw [he]
    exact Measurable.ite hk.isClosed.measurableSet (((continuous_star.measurable.comp mg).mul S.hm).mul mg) measurable_const
  ha := lt_min one_pos S.ha
  hb := zero_lt_one.trans_le (le_max_left _ _)
  lo u := by
    split
    · rename_i h
      refine (scalar_order (min_le_right _ _)).trans ?_
      simpa only [rotateLine_scalar S.a (hu u h)] using rotateLine_order (S.lo u) (V u)
    · exact (scalar_order (min_le_left _ _)).trans_eq (one_smul ℝ _)
  up u := by
    split
    · rename_i h
      refine le_trans ?_ (scalar_order (le_max_right _ _))
      simpa only [rotateLine_scalar S.b (hu u h)] using rotateLine_order (S.up u) (V u)
    · exact (one_smul ℝ (1 : Space d)).symm.trans_le (scalar_order (le_max_left _ _))

theorem rotateLine_on {u : ℝ} (h : u ∈ K) :
    (rotateLine S K V hk hc hu).P u = (V u)ᴴ * S.P u * V u := by
  simp [rotateLine,h]

theorem rotateLine_off {u : ℝ} (h : u ∉ K) :
    (rotateLine S K V hk hc hu).P u = 1 := by
  simp [rotateLine,h]

theorem rotateLine_bounds (hs : ∀ u ∉ K, S.P u = 1) (u : ℝ) :
    S.a • (1 : Space d) ≤ (rotateLine S K V hk hc hu).P u ∧
      (rotateLine S K V hk hc hu).P u ≤ S.b • (1 : Space d) := by
  by_cases h : u ∈ K
  · rw [rotateLine_on S K V hk hc hu h]
    constructor
    · simpa only [rotateLine_scalar S.a (hu u h)] using rotateLine_order (S.lo u) (V u)
    · simpa only [rotateLine_scalar S.b (hu u h)] using rotateLine_order (S.up u) (V u)
  rw [rotateLine_off S K V hk hc hu h]
  simpa only [hs u h] using And.intro (S.lo u) (S.up u)

end

theorem rotateLine_norm {U V : Space d} (hu : U ∈ unitaryGroup (Fin d) ℂ)
    (hv : V ∈ unitaryGroup (Fin d) ℂ) (P : Space d) :
    ‖Vᴴ * P * V - Uᴴ * P * U‖ ≤ 2 * ‖P‖ * ‖V - U‖ := by
  have e : Vᴴ * P * V - Uᴴ * P * U = (V - U)ᴴ * P * V + Uᴴ * (P * (V - U)) := by
    rw [conjTranspose_sub,Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_sub,
      Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc]
    abel
  have h : Uᴴ ∈ unitary (Space d) := by
    change star U ∈ unitary (Space d)
    exact Unitary.star_mem hu
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [CStarRing.norm_mul_mem_unitary _ hv,CStarRing.norm_mem_unitary_mul _ h]
  refine (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq ?_
  rw [← Matrix.star_eq_conjTranspose,norm_star]
  ring

theorem rotateLine_tendsto (S : LineData d) (K : Set ℝ) (V : ℕ → ℝ → Space d) (U : Space d)
    (hk : IsCompact K) (hc : ∀ n, ContinuousOn (V n) K)
    (hu : ∀ n u, u ∈ K → V n u ∈ unitaryGroup (Fin d) ℂ)
    (hU : U ∈ unitaryGroup (Fin d) ℂ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u ∈ K, ‖V n u - U‖ < ε) :
    Tendsto (fun n => (rotateLine S K (V n) hk (hc n) (hu n)).lpWeight) atTop
      (𝓝 (rotateLine S K (fun _ => U) hk continuousOn_const (fun _ _ => hU)).lpWeight) := by
  let R := rotateLine S K (fun _ => U) hk continuousOn_const (fun _ _ => hU)
  let T (n) := rotateLine S K (V n) hk (hc n) (hu n)
  apply lpWeight_tendsto T R R.ha (fun n => (T n).lo) R.lo
  intro ε he
  let c := 1 + 2 * ‖S.b • (1 : Space d)‖
  have hp : 0 < c := by unfold c; positivity
  filter_upwards [h (ε / c) (div_pos he hp)] with n hn
  intro u
  unfold T R
  by_cases h' : u ∈ K
  · rw [rotateLine_on _ _ _ _ _ _ h',rotateLine_on _ _ _ _ _ _ h']
    have b : ‖S.P u‖ ≤ ‖S.b • (1 : Space d)‖ :=
      CStarAlgebra.norm_le_norm_of_le_of_nonneg (S.up u) (fiber_pos S.ha (S.lo u)).posSemidef.nonneg
    have m : 2 * ‖S.P u‖ ≤ c := by unfold c; linarith
    exact ((rotateLine_norm hU (hu n u h') _).trans
      (mul_le_mul_of_nonneg_right m (norm_nonneg _))).trans_lt
        ((lt_div_iff₀' hp).mp (hn u h'))
  rw [rotateLine_off _ _ _ _ _ _ h',rotateLine_off _ _ _ _ _ _ h',sub_self,norm_zero]
  exact he

end LieMemory
