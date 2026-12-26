import QuantumCommon.PulseReturnPath
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
namespace QuantumCommon
open Matrix Filter Topology MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι κ I : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {P : I → Matrix ι ι ℂ} {Q : I → Matrix κ κ ℂ}
    {Ω : Set ℂ} {A : ℂ → PulseSpace ι κ}

theorem pulse_path_ae (a : I) (hp : ∀ i,(P i).PosDef) (hq : ∀ i,(Q i).PosDef)
    (f : I → ℝ → ℝ) (hv : ∀ i, i ≠ a → 0 < volume {u | 0 < f i u})
    (hg : ∀ i, i ≠ a → ∀ᵐ u : ℝ, 0 < f i u → pulseGood Ω A u (f i u)
      (pulseMean (P a) (P i) (f i u),pulseMean (Q a) (Q i) (f i u))) :
    pulsePresented Ω (CFC.log (P a),CFC.log (Q a))
      (pulseBaseline (CFC.log (P a),CFC.log (Q a)) A) P Q := by
  apply pulse_path a hp hq
  intro i hi
  have hf : ∃ᵐ u : ℝ, 0 < f i u := frequently_ae_iff.mpr (hv i hi).ne'
  obtain ⟨u,hu,he⟩ := (hf.and_eventually (hg i hi)).exists
  exact ⟨u,f i u,he hu⟩

omit [DecidableEq ι] [DecidableEq κ] in
theorem pulse_good_of_continuous (hs : Complex.re ⁻¹' Set.Ioo 0 1 ⊆ Ω)
    (hc : ContinuousOn A (Complex.re ⁻¹' Set.Icc 0 1))
    {u r : ℝ} (hr : 0 < r) {M : PulseSpace ι κ}
    (he : A (1+(u:ℂ)*Complex.I) * star (A (1+(u:ℂ)*Complex.I)) = M) :
    pulseGood Ω A u r M := by
  let z : ℕ → ℂ := fun n => ((1-(n:ℝ)⁻¹:ℝ):ℂ) + (u:ℂ)*Complex.I
  have hi : ∀ᶠ n in atTop, z n ∈ Complex.re ⁻¹' Set.Ioo 0 1 := by
    filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
    have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
    have hp := inv_pos.mpr (zero_lt_one.trans hn')
    have hu := inv_lt_one_of_one_lt₀ hn'
    simp only [Set.mem_preimage,Set.mem_Ioo,z,Complex.add_re,Complex.ofReal_re,
      Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero]
    constructor <;> linarith
  have hz : Tendsto z atTop (𝓝 (1+(u:ℂ)*Complex.I)) := by
    have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa only [z,sub_zero,Complex.ofReal_one,Function.comp_def] using
      ((Complex.continuous_ofReal.tendsto _).comp (ht.const_sub 1)).add_const ((u:ℂ)*Complex.I)
  refine ⟨_,z,hr,hi.mono fun _ h => hs h,hz,?_,he⟩
  apply (hc _ (by simp)).tendsto.comp
  exact tendsto_nhdsWithin_iff.mpr ⟨hz,hi.mono fun _ h => Set.Ioo_subset_Icc_self h⟩

theorem pulse_path_continuous (a : I) (hp : ∀ i,(P i).PosDef) (hq : ∀ i,(Q i).PosDef)
    (hs : Complex.re ⁻¹' Set.Ioo 0 1 ⊆ Ω)
    (hc : ContinuousOn A (Complex.re ⁻¹' Set.Icc 0 1))
    (f : I → ℝ → ℝ) (hv : ∀ i, i ≠ a → 0 < volume {u | 0 < f i u})
    (hg : ∀ i, i ≠ a → ∀ᵐ u : ℝ, 0 < f i u →
      A (1+(u:ℂ)*Complex.I) * star (A (1+(u:ℂ)*Complex.I)) =
        (pulseMean (P a) (P i) (f i u),pulseMean (Q a) (Q i) (f i u))) :
    pulsePresented Ω (CFC.log (P a),CFC.log (Q a))
      (pulseBaseline (CFC.log (P a),CFC.log (Q a)) A) P Q := by
  apply pulse_path_ae a hp hq f hv
  exact fun i hi => (hg i hi).mono fun _ h h' => pulse_good_of_continuous hs hc h' (h h')

end QuantumCommon
