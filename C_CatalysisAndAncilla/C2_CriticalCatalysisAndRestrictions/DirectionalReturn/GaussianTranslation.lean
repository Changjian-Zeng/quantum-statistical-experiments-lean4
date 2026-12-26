import GaussianSeparation
noncomputable section
namespace GaussianRange
open Set Real Filter Topology
set_option maxHeartbeats 1600000

def profile (u x : ℝ) := exp (-log u/2-x^2/(2*u))
def kernel (u v B x : ℝ) := profile u x - exp B * profile v x

variable {u v B : ℝ}

theorem kernel_cont (u v B : ℝ) : Continuous (kernel u v B) := by
  unfold kernel profile
  fun_prop

theorem ends (hu : 0 < u) (hv : u < v) (B : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ t : ℝ, R ≤ |t| → kernel u v B t < 0 := by
  let d := 1/u-1/v
  have hd : 0 < d := sub_pos.mpr (one_div_lt_one_div_of_lt hu hv)
  obtain ⟨R,h⟩ := exists_gt (max (1:ℝ) ((log v-log u-2*B)/d))
  obtain ⟨p,q⟩ := max_lt_iff.mp h
  refine ⟨R,by linarith,fun t ht => ?_⟩
  have a : (log v-log u-2*B)/d < t^2 := q.trans_le (by nlinarith [sq_abs t])
  have z := (div_lt_iff₀ hd).mp a
  rw [kernel,sub_neg,profile,profile,← exp_add,exp_lt_exp]
  unfold d at z
  linear_combination z/2

abbrev Band (r : ℝ) := Set.Icc (-r) r
def coord (r : ℝ) : C(Band r,ℝ) := ⟨Subtype.val,continuous_subtype_val⟩

def graph (r u v B y : ℝ) : C(Band r,ℝ) :=
  ⟨fun x => kernel u v B (x-y),(kernel_cont _ _ _).comp (continuous_subtype_val.sub continuous_const)⟩

def wave (r u y : ℝ) : C(Band r,ℝ) :=
  NormedSpace.exp ((-log u/2) • (1 : C(Band r,ℝ)) -
    (2*u)⁻¹ • ((coord r - y • (1:C(Band r,ℝ)))*(coord r - y • (1:C(Band r,ℝ)))))

theorem wave_apply (r u y : ℝ) (x : Band r) :
    wave r u y x = profile u ((x:ℝ)-y) := by
  unfold wave
  let e := ContinuousMap.evalAlgHom ℝ ℝ x
  have he : Continuous e := continuous_eval_const x
  rw [show ∀ f : C(Band r,ℝ), f x = e f from fun _ => rfl,NormedSpace.map_exp e he]
  rw [profile,Real.exp_eq_exp_ℝ]
  congr 1
  simp [e,coord,div_eq_mul_inv,pow_two]
  ring

theorem wave_analytic (r u y : ℝ) : AnalyticAt ℝ (wave r u) y := by
  have h : AnalyticAt ℝ (fun t : ℝ => coord r - t • (1:C(Band r,ℝ))) y :=
    analyticAt_const.sub (analyticAt_id.fun_smul analyticAt_const)
  exact (NormedSpace.exp_analytic _).comp (analyticAt_const.sub
    (analyticAt_const.fun_smul (h.fun_mul h)))

theorem graph_analytic (r u v B y : ℝ) : AnalyticAt ℝ (graph r u v B) y := by
  have h : graph r u v B = fun t => wave r u t - exp B • wave r v t := by
    funext t
    ext x
    simp [wave_apply,kernel,graph]
  rw [h]
  exact (wave_analytic r u y).sub (analyticAt_const.fun_smul (wave_analytic r v y))

def Uniform (r u v B A : ℝ) :=
  Mixture (fun y : Band A => graph r u v B y)

theorem shifted {r A s : ℝ} (hu : 0 < u) (hv : u < v) (hs : 0 ≤ s) (lt : s < A)
    (neg : ¬ Uniform r u v B A) :
    ∃ (L : C(Band r,ℝ) →L[ℝ] ℝ) (S : Finset ℝ), S.Nonempty ∧
      (∀ f, StrictNegative f → L f < 0) ∧
      ∀ y : Band s, 0 < ∑ t ∈ S, L (graph r u v B (y+t)) := by
  classical
  have ha := hs.trans_lt lt
  letI : Nonempty (Band A) := ⟨⟨0,neg_nonpos.mpr ha.le,ha.le⟩⟩
  obtain ⟨L,hL,h⟩ := separation _ neg
  let f : ℝ → ℝ := fun y => L (graph r u v B y)
  have hf : AnalyticOnNhd ℝ f univ := fun x _ =>
    (L.analyticAt _).comp (graph_analytic _ _ _ _ _)
  obtain ⟨R,_,he⟩ := ends hu hv B
  have b : f (r+R) < 0 := hL _ fun x =>
    he _ (by linarith [x.property.2,neg_le_abs ((x:ℝ)-(r+R))])
  let T := Band (A-s)
  let U : T → Set ℝ := fun t => {y | 0 < f (y+t)}
  have op (t : T) : IsOpen (U t) := isOpen_lt continuous_const
    (hf.continuous.comp (continuous_id.add continuous_const))
  have cover : Set.Icc (-s) s ⊆ ⋃ t, U t := by
    intro y hy
    by_contra bad
    have z : f =ᶠ[𝓝 y] (fun _ => 0) := by
      filter_upwards [Ioo_mem_nhds (show y-(A-s) < y by linarith)
        (show y < y+(A-s) by linarith)] with w hw
      have a : w ∈ Set.Icc (-A) A := ⟨by linarith [hy.1,hw.1],by linarith [hy.2,hw.2]⟩
      refine le_antisymm (le_of_not_gt fun q => bad ?_) (h ⟨w,a⟩)
      refine mem_iUnion.mpr ⟨⟨w-y,by constructor <;> linarith [hw.1,hw.2]⟩,?_⟩
      change 0 < f (y+(w-y))
      simpa using q
    have eq := hf.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
      isPreconnected_univ (mem_univ y) z
    exact b.ne (eq (mem_univ _))
  obtain ⟨S,hS⟩ := isCompact_Icc.elim_finite_subcover U op cover
  let D : Finset ℝ := S.image Subtype.val
  have witness (y : Band s) : ∃ t ∈ D, 0 < f (y+t) := by
    obtain ⟨t,ht⟩ := mem_iUnion.mp (hS y.property)
    obtain ⟨a,b⟩ := mem_iUnion.mp ht
    exact ⟨t,Finset.mem_image_of_mem _ a,b⟩
  obtain ⟨t,ht,_⟩ := witness ⟨0,neg_nonpos.mpr hs,hs⟩
  refine ⟨L,D,⟨t,ht⟩,hL,fun y => Finset.sum_pos' ?_ (witness y)⟩
  intro t h₀
  obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp h₀
  exact h ⟨(y:ℝ)+(w:ℝ),by constructor <;> linarith [y.property.1,y.property.2,
    w.property.1,w.property.2]⟩

end GaussianRange