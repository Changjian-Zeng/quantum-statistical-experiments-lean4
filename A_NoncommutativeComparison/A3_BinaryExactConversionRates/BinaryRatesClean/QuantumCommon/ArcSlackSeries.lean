import QuantumCommon.ArcSlackBound

/-! Limits of the two polynomial trials and their exact cubic remainders. -/
namespace QuantumCommon
open Matrix QCert Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 700000

variable {I α : Type} [Fintype I] [DecidableEq I] {l : Filter α}
    {H L : Sq I} {δ : ℝ} {t : α → ℝ} {p b W V f : α → Sq I}
    {p₀ b₀ W₀ V₀ : Sq I}

omit [Fintype I] in
theorem arcSlack_series_hermitian (hh : H.IsHermitian) (hl : L.IsHermitian) (s : ℝ) :
    (indexDegree_series s H L).IsHermitian := by
  simp [IsHermitian,indexDegree_series,hh.eq,hl.eq]

omit [Fintype I] in
theorem arcSlack_trial (ht : Tendsto t l (𝓝 0))
    (hp : Tendsto p l (𝓝 p₀)) (hb : Tendsto b l (𝓝 b₀)) :
    Tendsto (fun x => indexDegree_series (t x) (p x) (b x)) l (𝓝 1) := by
  have h := (Complex.continuous_ofReal.tendsto _).comp ht
  simpa [indexDegree_series,Function.comp_def] using
    ((tendsto_const_nhds (x := (1 : Sq I))).add (h.smul hp)).add ((h.pow 2).smul hb)

omit [DecidableEq I] in
theorem arcSlack_rest (ht : Tendsto t l (𝓝 0))
    (hp : Tendsto p l (𝓝 p₀)) (hb : Tendsto b l (𝓝 b₀))
    (hw : Tendsto W l (𝓝 W₀)) (hv : Tendsto V l (𝓝 V₀)) :
    Tendsto (fun x => indexDegree_rest (t x) (p x) (b x) (W x) (V x)) l
      (𝓝 (indexDegree_rest 0 p₀ b₀ W₀ V₀)) := by
  have h := (Complex.continuous_ofReal.tendsto _).comp ht
  have ha := hw.add hp
  have hB := (hv.add (hw.mul hp)).add hb
  have hc := (hv.mul hp).add (hw.mul hb)
  have hd := hv.mul hb
  have hu := (hc.add (hp.star.mul hB)).add (hb.star.mul ha)
  have hx := h.smul ((hd.add (hp.star.mul hc)).add (hb.star.mul hB))
  have hy := (h.pow 2).smul ((hp.star.mul hd).add (hb.star.mul hc))
  have hz := (h.pow 3).smul (hb.star.mul hd)
  exact ((hu.add hx).add hy).add hz

theorem arcSlack_constant (hh : H.IsHermitian) (hl : L.IsHermitian) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), (indexDegree_series s H L).PosSemidef := by
  apply arcSlack_limit (δ := 1) zero_lt_one
    (Eventually.of_forall (arcSlack_series_hermitian hh hl))
  simpa using arcSlack_trial (t := id) (p := fun _ => H) (b := fun _ => L)
    (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) tendsto_id)
    tendsto_const_nhds tendsto_const_nhds

theorem arcSlack_expanded (hd : 0 < δ) (hs : ∀ᶠ x in l, 0 < t x)
    (ht : Tendsto t l (𝓝 0)) (hh : H.IsHermitian) (hl : L.IsHermitian)
    (hp : Tendsto p l (𝓝 p₀)) (hb : Tendsto b l (𝓝 b₀))
    (hw : Tendsto W l (𝓝 W₀)) (hv : Tendsto V l (𝓝 V₀))
    (hf : ∀ x, (f x).IsHermitian)
    (he : Tendsto (fun x => ((t x:ℂ)^2)⁻¹ •
      (f x - indexDegree_series (t x) (W x) (V x))) l (𝓝 0))
    (ha : ∀ᶠ x in l, indexDegree_coeff (p x) (b x) H L = (1,W x,V x) ∧
        indexDegree_coeff (-(p x)) (p x * p x - b x) (W x) (V x) = (1,H,L)) :
    ∀ᶠ x in l,
      let P := indexDegree_series (t x) (p x) (b x)
      let Q := indexDegree_series (t x) (-(p x)) (p x * p x - b x)
      (f x - Pᴴ * indexDegree_series (t x) H (L - (δ:ℂ) • 1) * P).PosSemidef ∧
      (indexDegree_series (t x) H (L + (δ:ℂ) • 1) - Qᴴ * f x * Q).PosSemidef := by
  have hm (x : α) := arcSlack_series_hermitian hh hl (t x)
  have hr := arcSlack_rest ht hp hb (tendsto_const_nhds (x := H)) (tendsto_const_nhds (x := L))
  have hs' := arcSlack_rest ht hp.neg ((hp.mul hp).sub hb) hw hv
  have e := arcSlack_lower hd hs ht (arcSlack_trial ht hp hb) hr hm hf he (by
    filter_upwards [ha] with x hx
    simpa only [hx.1] using indexDegree_expansion (t x) (p x) (b x) H L)
  have g := arcSlack_upper hd hs ht (arcSlack_trial ht hp.neg ((hp.mul hp).sub hb))
      hs' hm hf he (by
    filter_upwards [ha] with x hx
    simpa only [hx.2] using indexDegree_expansion (t x) (-(p x)) (p x * p x - b x) (W x) (V x))
  filter_upwards [e,g] with x hx hy
  simpa only [indexDegree_series,smul_add,smul_sub,← add_sub_assoc,← add_assoc] using And.intro hx hy

end QuantumCommon
