import FlagCenter
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
namespace SlopeSufficiency
open Real Matrix QuantumFlags FlagSlopes FlagSplice FlagConstant FlagMixture FlagCompletion Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2800000
variable {I O J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]
  {X Y E : Matrix I I ℂ} {U V : Matrix O O ℂ} {s t h d r a b : ℝ}


variable {p q x y γ c L : ℝ}

def left (p q x y : ℝ) := y + (1-q)*((x-y)/(p-q))
def right (p q x y : ℝ) := y - q*((x-y)/(p-q))
def between (p q L x y : ℝ) := left p q x y ∈ Set.Ioo 0 L ∧ right p q x y ∈ Set.Ioo 0 L
def response (E : Matrix I I ℂ) (p q x y : ℝ) :=
  readout E (left p q x y) (right p q x y)

theorem response_pos (pr : Probe X Y E p q) (u : between p q L x y) :
    0 ≤ response E p q x y ∧ response E p q x y ≤ L • (1 : Matrix I I ℂ) :=
  ⟨readout_pos pr.pos pr.cap u.1.1.le u.2.1.le,readout_cap pr.pos pr.cap u.1.2.le u.2.2.le⟩

theorem response_trace (pr : Probe X Y E p q) (tx : X.trace = 1) (ty : Y.trace = 1)
    (x y : ℝ) :
    (X * response E p q x y).trace = x ∧ (Y * response E p q x y).trace = y := by
  unfold response
  rw [readout_trace tx pr.first,readout_trace ty pr.second]
  constructor
  · congr 1
    unfold left right
    field_simp [(sub_pos.mpr pr.sep).ne']
    ring
  congr 1
  unfold left right
  ring

omit [Fintype I] in
theorem continuous_response {Z : Type} [TopologicalSpace Z] {x y : Z → ℝ}
    (E : Matrix I I ℂ) (p q : ℝ) (a : Continuous x) (b : Continuous y) :
    Continuous (fun t => response E p q (x t) (y t)) := by
  unfold response readout left right
  fun_prop

theorem between.eventually {Z : Type} {l : Filter Z} {u v : Z → ℝ}
    (g : between p q L x y) (a : Tendsto u l (𝓝 x)) (b : Tendsto v l (𝓝 y)) :
    ∀ᶠ z in l, between p q L (u z) (v z) := by
  have t := (a.sub b).div_const (p-q)
  exact ((b.add (t.const_mul (1-q))).eventually (isOpen_Ioo.mem_nhds g.1)).and
    ((b.sub (t.const_mul q)).eventually (isOpen_Ioo.mem_nhds g.2))

theorem between.scale (g : between p q L x y) (hc : 0 < c) :
    between p q (c*L) (c*x) (c*y) := by
  unfold between
  rw [show left p q (c*x) (c*y) = c * left p q x y by unfold left; ring,
    show right p q (c*x) (c*y) = c * right p q x y by unfold right; ring]
  exact ⟨⟨mul_pos hc g.1.1,mul_lt_mul_of_pos_left g.1.2 hc⟩,
    ⟨mul_pos hc g.2.1,mul_lt_mul_of_pos_left g.2.2 hc⟩⟩

theorem between.mono (g : between p q L x y) (m : L ≤ a) : between p q a x y :=
  ⟨⟨g.1.1,g.1.2.trans_le m⟩,⟨g.2.1,g.2.2.trans_le m⟩⟩

theorem shift_exists (p q : ℝ) (hL : 1 < L) :
    ∃ c : ℝ, 0 < c ∧ between p q L 1 (exp c) ∧ between p q L 1 (exp (-c)) := by
  have a : between p q L 1 1 := by simpa [between,left,right] using hL
  have b : Tendsto (fun c : ℝ => c) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have x : Tendsto exp (𝓝[>] (0:ℝ)) (𝓝 1) := by simpa using b.rexp
  have y : Tendsto (fun c => exp (-c)) (𝓝[>] (0:ℝ)) (𝓝 1) := by simpa using b.neg.rexp
  exact ((show ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c from self_mem_nhdsWithin).and ((a.eventually tendsto_const_nhds x).and
    (a.eventually tendsto_const_nhds y))).exists

theorem factor_eq (s h : ℝ) : factor s h = h * dslope exp 0 (s*h) := by
  by_cases a : s = 0
  · simp [a,factor,dslope_same,(hasDerivAt_exp 0).deriv]
  by_cases b : h = 0
  · simp [b,factor]
  rw [factor,if_neg a,dslope_of_ne _ (mul_ne_zero a b),slope_def_field,sub_zero,exp_zero]
  field_simp

theorem factor_continuous {Z : Type} [TopologicalSpace Z] {u v : Z → ℝ}
    (a : Continuous u) (b : Continuous v) :
    Continuous (fun z => factor (u z) (v z)) := by
  have e : Continuous (dslope exp 0) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases h : x = 0
    · rw [h,continuousAt_dslope_same]
      exact (hasDerivAt_exp 0).differentiableAt
    exact (continuousAt_dslope_of_ne h).mpr continuous_exp.continuousAt
  simp only [factor_eq]
  exact b.mul (e.comp (a.mul b))

def offset (s c γ z : ℝ) := γ * exp (-(s*c)) - z / factor s c

theorem offset_continuous {Z : Type} [TopologicalSpace Z] {u v : Z → ℝ}
    (a : Continuous u) (b : Continuous v) (γ : ℝ) (hc : 0 < c) :
    Continuous (fun z => offset (u z) c γ (v z)) :=
  (continuous_const.mul (a.mul continuous_const).neg.rexp).sub
    (b.div (factor_continuous a continuous_const) (fun _ => factor_ne _ hc))

theorem offset_cancel (s γ z : ℝ) (hc : 0 < c) :
    factor s c * offset s c γ z + factor s (-c) * γ + z = 0 := by
  unfold offset
  rw [factor_neg,mul_sub,mul_div_cancel₀ _ (factor_ne _ hc)]
  ring

theorem offset_exists (s : ℝ) (a : between p q L 1 (exp c))
    (hL : 0 < L) (hd : 0 < d) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ d ∧
      between p q d (offset s c γ 0) (offset (s-1) c γ 0) := by
  let γ := min d (d/(exp (-(s*c))*L))
  have hγ : 0 < γ := lt_min hd (div_pos hd (mul_pos (exp_pos _) hL))
  have b := a.scale (mul_pos hγ (exp_pos (-(s*c))))
  have l : γ * exp (-(s*c))*L ≤ d := by
    rw [mul_assoc]
    exact (le_div_iff₀ (mul_pos (exp_pos _) hL)).mp (min_le_right _ _)
  refine ⟨γ,hγ,min_le_left _ _,?_⟩
  have e : exp (-((s-1)*c)) = exp (-(s*c))*exp c := by
    rw [← exp_add]
    congr 1
    ring
  simpa [offset,e,mul_assoc] using b.mono l

end SlopeSufficiency
