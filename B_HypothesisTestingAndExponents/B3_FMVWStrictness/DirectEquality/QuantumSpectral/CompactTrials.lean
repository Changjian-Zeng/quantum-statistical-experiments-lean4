import QuantumSpectral.CompactProducts
import QuantumSpectral.MeasureLimit
import QuantumSpectral.SparseAmplify
import QuantumSpectral.BlockCubature

noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}
open Set Filter ZeroInterDuality MeasureTheory
variable {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] [Nonempty K]
    {A : K → Space m} {C : Space m}

def Measured (A : K → Space m) (C : Space m) : Prop :=
  ∃ μ : ProbabilityMeasure K, ∀ n : ℕ, ∀ f : Space m → ℝ, Trial m n f →
    f C ≤ ∫ x, f (A x) ∂(μ : Measure K)

def JointFinite (A : K → Space m) (C : Space m) : Prop :=
  ∀ N : ℕ, ∃ s : ℕ, s ≤ (∑ j : Fin (N+1), 2*(m^j.val)^2)+1 ∧
    ∃ p : Fin s → K, ∃ w : Fin s → ℝ, Prior w ∧
      ∀ n : ℕ, n ≤ N → MixedDom (A ∘ p) C n w

def CompactSparse (A : K → Space m) (C : Space m) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop,
    ∃ s : ℕ, ∃ p : Fin s → K, ∃ w : Fin s → ℝ, Prior w ∧
      matTensorPow C n ≤ scale ε n • (∑ i, w i • matTensorPow (A (p i)) n)

def SparseHit (A : K → Space m) (C : Space m) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, ∀ f : Space m → ℝ, Trial m n f →
    ∃ x : K, f C ≤ scale ε n * f (A x)

omit [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K] [Nonempty K] in
theorem Trial.continuous {n : ℕ} {f : Space m → ℝ} (hf : Trial m n f)
    (ka : Continuous A) (ha : ∀ i, (A i).PosSemidef) :
    Continuous (fun x => f (A x)) := by
  obtain ⟨T,_,e⟩ := hf
  have tr : Poly (fun Z : Space (m^n) => Z.trace) :=
    poly_sum Finset.univ (fun Z i => Z i i) (fun i => Poly.entry i i)
  have eq : (fun x => f (A x)) = (fun x => (matTensorPow (A x) n * T).trace.re) :=
    funext fun i => e _ (ha i)
  rw [eq]
  exact Complex.continuous_re.comp (tr.cont.comp (((word_continuous n).comp ka).mul continuous_const))

theorem trial_measure (ka : Continuous A) (ha : ∀ i, (A i).PosSemidef)
    (hc : C.PosSemidef) (h : TrialMax A C) : Measured A C := by
  have eu : (fun _ => 1) ∈ ratios A C := ⟨0,_,empty_trial m,one_pos,fun _ => (div_one _).symm⟩
  have nn (v) (hv : v ∈ ratios A C) (i : K) : 0 ≤ v i := by
    obtain ⟨n,f,hf,fc,e⟩ := hv
    rw [e]
    exact div_nonneg (hf.nonneg (ha i)) fc.le
  have cont (v) (hv : v ∈ ratios A C) : Continuous v := by
    obtain ⟨n,f,hf,_,e⟩ := hv
    rw [funext e]
    exact (hf.continuous ka ha).div_const _
  have hit (v) (hv : v ∈ ratios A C) : ∃ i, 1 ≤ v i := by
    obtain ⟨n,f,hf,fc,e⟩ := hv
    obtain ⟨i,hi⟩ := h n f hf
    exact ⟨i,by rw [e];exact (one_le_div fc).mpr hi⟩
  obtain ⟨μ,all⟩ := measure_limit _ cont (finite_prior_approx _ cont nn
    (fun _ x _ y => ratios_mul x y) hit eu)
  refine ⟨μ,fun n f hf => ?_⟩
  rcases (hf.nonneg hc).eq_or_lt with hz|pos
  · rw [← hz]
    exact integral_nonneg fun i => hf.nonneg (ha i)
  have k := all (fun i => f (A i)/f C) ⟨n,f,hf,pos,fun _ => rfl⟩
  rw [integral_div] at k
  exact (one_le_div pos).mp k

theorem measured_finite (ka : Continuous A) (ha : ∀ i, (A i).PosSemidef)
    (hc : C.PosSemidef) (h : Measured A C) : JointFinite A C := by
  obtain ⟨μ,k⟩ := h
  intro N
  obtain ⟨s,b,p,w,hw,agree⟩ := finite_blocks A ha ka μ N
  refine ⟨s,b,p,w,hw,fun n hn => ?_⟩
  apply (mixed_iff_trials (A := A ∘ p) (fun i => ha (p i)) hc hw.1).mpr
  intro f hf
  exact (k n f hf).trans_eq (agree n hn f hf)

end QuantumSpectral
