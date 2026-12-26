import AngleDirectional
import AngleColumn

noncomputable section
namespace ArcDifferential
open Real MeasureTheory Filter Topology Set
set_option maxHeartbeats 1100000

abbrev Coord := ℝ × ℝ × ℝ
def D (f : Coord → ℝ) (d p : Coord) : ℝ := deriv (fun a : ℝ => f (p+a • d)) 0
def field (F : ℝ → ℂ) (G : Coord → ℝ → ℂ) (u θ : ℝ) (l : List Coord) (p : Coord) : ℝ :=
  (2*π*u)⁻¹ * ∫ t in -θ..θ,
    ((l.map (fun d => G d t)).prod * Complex.exp (F t + G p t)).re

variable {θ : ℝ} {F E T : ℝ → ℂ}

def kernel (F E T : ℝ → ℂ) (a t : ℝ) : ℝ :=
  (E t * Complex.exp (F t + (a:ℂ)*T t)).re

theorem diff_kernel (F E T : ℝ → ℂ) (a t : ℝ) :
    HasDerivAt (fun b => kernel F E T b t) (kernel F (T*E) T a t) a := by
  have hc : HasDerivAt (fun b : ℝ => (b:ℂ)*T t) (T t) a := by
    simpa using ((hasDerivAt_id' a).ofReal_comp.mul_const (T t))
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt a
    ((hc.const_add (F t)).cexp.const_mul (E t))
  convert! h using 1
  change (T t * E t * Complex.exp _).re = (E t * (Complex.exp _ * T t)).re
  rw [mul_comm (T t),mul_assoc,mul_comm (T t)]

theorem diff_integral (ha : 0 ≤ θ) (hf : ContinuousOn F (Icc (-θ) θ))
    (he : ContinuousOn E (Icc (-θ) θ)) (ht : ContinuousOn T (Icc (-θ) θ)) :
    HasDerivAt (fun a => ∫ t in -θ..θ, kernel F E T a t)
      (∫ t in -θ..θ, kernel F (T*E) T 0 t) 0 := by
  simp_rw [intervalIntegral.integral_of_le (neg_le_self ha)]
  have h {L : ℝ → ℂ} (e : ContinuousOn L (Icc (-θ) θ)) (a : ℝ) :
      IntegrableOn (kernel F L T a) (Ioc (-θ) θ) := by
    have m : ContinuousOn (kernel F L T a) (Icc (-θ) θ) := by
      unfold kernel
      fun_prop
    exact m.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  let s := Icc (-1:ℝ) 1 ×ˢ Icc (-θ) θ
  have u : ContinuousOn (fun p : ℝ × ℝ => F p.2) s :=
    hf.comp continuous_snd.continuousOn (fun _ hx => hx.2)
  have v : ContinuousOn (fun p : ℝ × ℝ => T p.2) s :=
    ht.comp continuous_snd.continuousOn (fun _ hx => hx.2)
  have w : ContinuousOn (fun p : ℝ × ℝ => (T*E) p.2) s :=
    (ht.mul he).comp continuous_snd.continuousOn (fun _ hx => hx.2)
  have e : ContinuousOn (fun p : ℝ × ℝ => kernel F (T*E) T p.1 p.2) s := by
    have a : Continuous (fun p : ℝ × ℝ => (p.1:ℂ)) := by fun_prop
    exact Complex.continuous_re.comp_continuousOn (w.mul
      (Complex.continuous_exp.comp_continuousOn (u.add (a.continuousOn.mul v))))
  have hs : IsCompact s := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn e
  have m : Integrable (fun _ : ℝ => B) (volume.restrict (Ioc (-θ) θ)) := integrable_const _
  have near : Icc (-1:ℝ) 1 ∈ 𝓝 0 := Icc_mem_nhds (by norm_num) (by norm_num)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := kernel F E T) (F' := kernel F (T*E) T) near
    (Eventually.of_forall fun b => (h he b).aestronglyMeasurable) (h he 0)
    (h (ht.mul he) 0).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
      exact fun x hx => hB (x,t) ⟨hx,Ioc_subset_Icc_self ht'⟩)
    m (Eventually.of_forall fun t x _ => diff_kernel F E T x t)).2

structure Arc (F : ℝ → ℂ) (G : Coord → ℝ → ℂ) (θ : ℝ) : Prop where
  pos : 0 ≤ θ
  base : ContinuousOn F (Icc (-θ) θ)
  inc : ∀ d, ContinuousOn (G d) (Icc (-θ) θ)
  affine : ∀ p d (a t : ℝ), G (p+a • d) t = G p t + (a:ℂ)*G d t

variable {G : Coord → ℝ → ℂ} {u : ℝ}

theorem Arc.diff (h : Arc F G θ) (u : ℝ) (l : List Coord) (p d : Coord) :
    HasDerivAt (fun a : ℝ => field F G u θ l (p+a • d)) (field F G u θ (d::l) p) 0 := by
  have aux (m : List Coord) :
      ContinuousOn (fun t => (m.map (fun e => G e t)).prod) (Icc (-θ) θ) := by
    induction m with
    | nil => simpa using (continuousOn_const (s := Icc (-θ) θ) (c := (1:ℂ)))
    | cons d l ih => simpa only [List.map_cons,List.prod_cons] using! (h.inc d).mul ih
  have e := (diff_integral h.pos (h.base.add (h.inc p)) (aux l) (h.inc d)).const_mul
    ((2*π*u)⁻¹)
  simpa only [kernel,field,h.affine,Pi.mul_apply,Pi.add_apply,Complex.ofReal_zero,zero_mul,
    add_zero,add_assoc,List.map_cons,List.prod_cons] using! e

theorem Arc.direction (h : Arc F G θ) (u : ℝ) (l : List Coord) (d : Coord) :
    D (field F G u θ l) d = field F G u θ (d::l) :=
  funext fun p => (h.diff u l p d).deriv

def ratio (F : ℝ → ℂ) (G : Coord → ℝ → ℂ) (u θ : ℝ) (l : List Coord) (p : Coord) : ℝ :=
  field F G u θ l p / field F G u θ [] p

variable {p : Coord}

theorem Arc.near (h : Arc F G θ) (hp : field F G u θ [] p ≠ 0) (d : Coord) :
    ∀ᶠ a : ℝ in 𝓝 0, field F G u θ [] (p+a • d) ≠ 0 :=
  (h.diff u [] p d).continuousAt.eventually_ne (by simpa using hp)

theorem Arc.ratio_diff (h : Arc F G θ) (hp : field F G u θ [] p ≠ 0) (l : List Coord) (d : Coord) :
    HasDerivAt (fun a : ℝ => ratio F G u θ l (p+a • d))
      (ratio F G u θ (d::l) p - ratio F G u θ l p * ratio F G u θ [d] p) 0 := by
  convert! (h.diff u l p d).div (h.diff u [] p d) (by simpa using hp) using 1
  simp only [ratio, zero_smul, add_zero]
  field_simp

def logarithm (F : ℝ → ℂ) (G : Coord → ℝ → ℂ) (u θ : ℝ) (p : Coord) :=
  log (field F G u θ [] p)

theorem Arc.first (h : Arc F G θ) (hp : field F G u θ [] p ≠ 0) (d : Coord) :
    HasDerivAt (fun a : ℝ => logarithm F G u θ (p+a • d))
      (ratio F G u θ [d] p) 0 := by
  simpa only [logarithm,ratio,zero_smul,add_zero] using
    (h.diff u [] p d).log (by simpa using hp)

theorem Arc.second (h : Arc F G θ) (hp : field F G u θ [] p ≠ 0) (d e : Coord) :
    HasDerivAt (fun a : ℝ => D (logarithm F G u θ) d (p+a • e))
      (ratio F G u θ [e,d] p - ratio F G u θ [d] p * ratio F G u θ [e] p) 0 := by
  apply (h.ratio_diff hp [d] e).congr_of_eventuallyEq
  filter_upwards [h.near hp e] with a ha
  exact (h.first ha d).deriv

theorem Arc.third (h : Arc F G θ) (hp : field F G u θ [] p ≠ 0) (d e f : Coord) :
    HasDerivAt (fun a : ℝ => D (D (logarithm F G u θ) d) e (p+a • f))
      (ratio F G u θ [f,e,d] p - ratio F G u θ [e,d] p * ratio F G u θ [f] p -
        ((ratio F G u θ [f,d] p - ratio F G u θ [d] p * ratio F G u θ [f] p) *
          ratio F G u θ [e] p + ratio F G u θ [d] p *
          (ratio F G u θ [f,e] p - ratio F G u θ [e] p * ratio F G u θ [f] p))) 0 := by
  have m := (h.ratio_diff hp [e,d] f).sub
    ((h.ratio_diff hp [d] f).mul (h.ratio_diff hp [e] f))
  simp only [zero_smul,add_zero] at m
  apply m.congr_of_eventuallyEq
  filter_upwards [h.near hp f] with a ha
  exact (h.second ha d e).deriv

end ArcDifferential

