import JumpFormula
import ArcSupport
import CauchyDomain

noncomputable section
namespace LieMemory
open MeasureTheory Matrix Filter Topology AddCircle Complex
open scoped Matrix.Norms.L2Operator
variable {d : ℕ} {K : Set ℝ} {S : LineData d}

def continued (S : LineData d) (z : ℂ) : Space d :=
  1 + cauchyField (fun t => S.forward t - (S.backward t)ᴴ) z

def openTrace (S : LineData d) (u : ℝ) : Space d :=
  continued S (stripCoordinate (1 + I * u))

theorem continued_inside (S : LineData d) {z : ℂ} (hz : ‖z‖ < 1) :
    continued S z = diskMatrix S.forward z :=
  (S.pair.jump_formula hz).symm

theorem continued_analytic (hk : IsCompact K) (hs : ∀ u ∉ K, S.P u = 1)
    {z : ℂ} (hz : z ∉ arcSupport K) : AnalyticAt ℂ (continued S) z := by
  refine analyticAt_const.add (cauchyField_analytic S.pair.jump_integrable
    (arcSupport_compact hk) ?_ hz)
  filter_upwards [S.pair.jump_ae] with t ht he
  rw [ht,circleData_off hs t he,sub_self,zero_mul]

theorem continued_strip (hk : IsCompact K) (hs : ∀ u ∉ K, S.P u = 1)
    {z : ℂ} (hz : |z.re| = 1) (ho : stripCoordinate z ∉ arcSupport K) :
    AnalyticAt ℂ (fun w => continued S (stripCoordinate w)) z :=
  (continued_analytic hk hs ho).comp (stripCoordinate_edge_analytic hz)

theorem openTrace_continuousAt (hk : IsCompact K) (hs : ∀ u ∉ K, S.P u = 1)
    {u : ℝ} (hu : u ∉ K) : ContinuousAt (openTrace S) u := by
  have he := continued_strip hk hs (by simp) (arcSupport_right_off hu)
  have hc : ContinuousAt (fun v : ℝ => 1 + I * v) u := by fun_prop
  exact he.continuousAt.comp (f := fun v : ℝ => 1 + I * v) hc

theorem openTrace_continuous (hk : IsCompact K) (hs : ∀ u ∉ K, S.P u = 1) :
    ContinuousOn (openTrace S) Kᶜ :=
  fun _ hu => (openTrace_continuousAt hk hs hu).continuousWithinAt

theorem openTrace_top (hk : IsCompact K) (hs : ∀ u ∉ K, S.P u = 1) :
    Tendsto (openTrace S) atTop (𝓝 (continued S I)) :=
  (continued_analytic hk hs (arcSupport_not_I K)).continuousAt.tendsto.comp strip_right_atTop

theorem openTrace_bot (hk : IsCompact K) (hs : ∀ u ∉ K, S.P u = 1) :
    Tendsto (openTrace S) atBot (𝓝 (continued S (-I))) :=
  (continued_analytic hk hs (arcSupport_not_neg_I K)).continuousAt.tendsto.comp strip_right_atBot

theorem strip_right_neBot (u : ℝ) :
    (𝓝[stripCone (1 + I * u) 1] (1 + I * u)).NeBot := by
  let w := (1 : ℂ) + I * u
  have hw : w.re = 1 := by simp [w]
  have h : Tendsto (fun s : ℝ => w - s) (𝓝[>] 0) (𝓝[stripCone w 1] w) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have ha : ContinuousAt (fun s : ℝ => w - s) 0 := by fun_prop
      simpa using ha.continuousWithinAt (s := Set.Ioi (0:ℝ)) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with s hs ht
      change 0 < s at hs
      change s < 1 at ht
      have hn : ‖w - (s : ℂ) - w‖ = s := by
        rw [show w - (s : ℂ) - w = -(s : ℂ) by abel,norm_neg,norm_real,
          Real.norm_eq_abs,abs_of_pos hs]
      change |(w - (s : ℂ)).re| < 1 ∧ ‖w - (s : ℂ) - w‖ ≤ 1 * (1 - |(w - (s : ℂ)).re|)
      rw [sub_re,hw,ofReal_re,abs_of_pos (sub_pos.mpr ht),hn]
      constructor <;> linarith
  exact h.neBot

theorem openTrace_limit (hk : IsCompact K) (hs : ∀ u ∉ K, S.P u = 1)
    {u : ℝ} (hu : u ∉ K) :
    StripLimit (stripMatrix S.forward) (1 + I * u) (openTrace S u) := by
  intro C _
  have he := continued_strip hk hs (by simp) (arcSupport_right_off hu)
  refine he.continuousAt.continuousWithinAt.tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact continued_inside S (stripCoordinate_norm hz.1)

theorem openTrace_ae (hk : IsCompact K) (hs : ∀ u ∉ K, S.P u = 1) :
    ∀ᵐ u : ℝ, u ∉ K → edgeForward S u = openTrace S u := by
  filter_upwards [edge_traces S] with u h hu
  have := strip_right_neBot u
  exact tendsto_nhds_unique (h.1 1 zero_le_one) (openTrace_limit hk hs hu 1 zero_le_one)

end LieMemory
