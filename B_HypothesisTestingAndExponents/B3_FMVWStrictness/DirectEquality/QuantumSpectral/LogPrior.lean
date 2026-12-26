import QuantumSpectral.MeasureLimit
import QuantumSpectral.CompactProducts
import QuantumSpectral.UniformPower

noncomputable section
namespace QuantumSpectral
open Set Filter MeasureTheory
open scoped Topology
variable {K : Type} [TopologicalSpace K] [CompactSpace K] [Nonempty K]

def LogRows (V : Set (K → ℝ)) : Set (K → ℝ) :=
  {g | ∃ f ∈ V, ∃ δ : ℝ, 0 < δ ∧ ∀ x, g x = 1 + Real.log (f x + δ)}

theorem finite_log {V : Set (K → ℝ)} (hc : ∀ f ∈ V, Continuous f)
    (hn : ∀ f ∈ V, ∀ x, 0 ≤ f x)
    (hm : ∀ f ∈ V, ∀ g ∈ V, (fun x => f x * g x) ∈ V)
    (hit : ∀ f ∈ V, ∃ x, 1 ≤ f x) (unit : (fun _ => (1:ℝ)) ∈ V)
    (F : Finset (K → ℝ)) (hf : ∀ g ∈ F, g ∈ LogRows V) (ε : ℝ) (he : 0 < ε) :
    ∃ n : ℕ, ∃ p : Fin n → K, ∃ w : Fin n → ℝ, Prior w ∧
      ∀ g ∈ F, 1-ε ≤ ∑ i, w i * g (p i) := by
  classical
  have step (g : ↥F) := (show ∃ f ∈ V, ∃ δ : ℝ, 0 < δ ∧
    ∀ x, g.val x = 1 + Real.log (f x + δ) from hf _ g.property)
  choose f mem δ pos eq using step
  have all : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ g : ↥F, ∀ x : K,
      (f g x)^t ≤ 1 + t*(Real.log (f g x + δ g) + ε/2) :=
    eventually_all.mpr fun g => uniform_power_cont _ (hc _ (mem g)) (hn _ (mem g))
      _ _ (pos g) (half_pos he)
  obtain ⟨t,ht,bound⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0)).and all).exists
  change 0 < t at ht
  let P := fun (u : K → ℝ) (x : K) => (u x)^t
  let W := P '' V
  have cont (v) (hv : v ∈ W) : Continuous v := by
    obtain ⟨u,hu,rfl⟩ := hv
    exact (hc u hu).rpow_const (fun _ => Or.inr ht.le)
  have nn (v) (hv : v ∈ W) (x) : 0 ≤ v x := by
    obtain ⟨u,hu,rfl⟩ := hv
    exact Real.rpow_nonneg (hn _ hu _) _
  have closed : ∀ v ∈ W, ∀ w ∈ W, (fun x => v x*w x) ∈ W := by
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
    exact ⟨_,hm u hu v hv,funext fun x => Real.mul_rpow (hn _ hu x) (hn _ hv x)⟩
  have one : (fun _ => (1:ℝ)) ∈ W :=
    ⟨_,unit,funext fun _ => Real.one_rpow t⟩
  have on (v) (hv : v ∈ W) : ∃ x, 1 ≤ v x := by
    obtain ⟨u,hu,rfl⟩ := hv
    obtain ⟨x,hx⟩ := hit _ hu
    exact ⟨x,Real.one_le_rpow hx ht.le⟩
  let G := Finset.univ.image fun g : ↥F => P (f g)
  have sub (v) (hv : v ∈ G) : v ∈ W := by
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hv
    exact ⟨_,mem g,rfl⟩
  obtain ⟨n,p,w,hw,h⟩ := finite_prior_approx W cont nn closed on one G sub (t*(ε/2)) (by positivity)
  refine ⟨n,p,w,hw,?_⟩
  intro u hu
  let g : ↥F := ⟨u,hu⟩
  have low := h (P (f g)) (Finset.mem_image.mpr ⟨g,Finset.mem_univ _,rfl⟩)
  have upper (i : Fin n) : w i * P (f g) (p i) ≤
      w i * (1-t+t*(ε/2)) + t*(w i*u (p i)) := by
    have b := mul_le_mul_of_nonneg_left (bound g (p i)) (hw.1 i)
    have e : u (p i) = 1+Real.log (f g (p i)+δ g) := eq g (p i)
    rw [e]
    exact b.trans_eq (by ring)
  have total := low.trans (Finset.sum_le_sum (s := Finset.univ) fun i _ => upper i)
  rw [Finset.sum_add_distrib,← Finset.sum_mul,hw.2,← Finset.mul_sum] at total
  apply (mul_le_mul_iff_right₀ ht).mp
  linarith

variable [T2Space K] [MeasurableSpace K] [BorelSpace K]

theorem log_measure {V : Set (K → ℝ)} (hc : ∀ f ∈ V, Continuous f)
    (hn : ∀ f ∈ V, ∀ x, 0 ≤ f x)
    (hm : ∀ f ∈ V, ∀ g ∈ V, (fun x => f x * g x) ∈ V)
    (hit : ∀ f ∈ V, ∃ x, 1 ≤ f x) (unit : (fun _ => (1:ℝ)) ∈ V) :
    ∃ μ : ProbabilityMeasure K, ∀ f ∈ V, ∀ δ : ℝ, 0 < δ →
      0 ≤ ∫ x, Real.log (f x + δ) ∂(μ : Measure K) := by
  have cl (f) (hf : f ∈ V) (δ : ℝ) (hd : 0 < δ) :
      Continuous (fun x => Real.log (f x + δ)) :=
    ((hc _ hf).add continuous_const).log (fun x => (add_pos_of_nonneg_of_pos (hn _ hf x) hd).ne')
  have continuous (g) (hg : g ∈ LogRows V) : Continuous g := by
    obtain ⟨f,hf,δ,hd,e⟩ := hg
    rw [funext e]
    exact continuous_const.add (cl f hf δ hd)
  obtain ⟨μ,h⟩ := measure_limit _ continuous (finite_log hc hn hm hit unit)
  refine ⟨μ,fun f hf δ hd => ?_⟩
  have r := h (fun x => 1 + Real.log (f x + δ)) ⟨f,hf,δ,hd,fun _ => rfl⟩
  rw [integral_add (integrable_const _) ((cl f hf δ hd).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)),integral_const] at r
  simpa using r

end QuantumSpectral
