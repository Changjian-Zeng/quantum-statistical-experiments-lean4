import CtTrimTags

namespace CentralTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {I J B W U : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype B] [DecidableEq B] [Fintype W] [Fintype U] [DecidableEq U]

omit [DecidableEq J] [Fintype U] in
theorem trim_tag_cost (a : W → U) (X Y : W → Sq J) {d : ℝ}
    (h : ∀ w, SplitCost (X w - Y w) d) (u : U) :
    SplitCost (ByTag a X u - ByTag a Y u) (ByTag a (fun _ => d) u) := by
  dsimp only
  rw [← sum_sub_distrib]
  apply split_sum
  intro w
  by_cases hw : a w = u
  · simpa [hw] using h w
  simp only [ite_eq_right hw,sub_self]
  exact ⟨0,0,PosSemidef.zero,PosSemidef.zero,by simp,by simp⟩

omit [DecidableEq J] in
theorem trim_scale_split (A X Y Z : Sq J) (hs : (A+X).PosSemidef)
    (hz : Z.PosSemidef) {ξ : ℝ} (hx : 0 ≤ ξ) (hx' : ξ ≤ 1)
    {r : ℂ} (hr : 0 ≤ r) {d : ℝ} (hd : 0 ≤ d) (h : SplitCost (X-Y) d) :
    SplitCost (A+X - (((1-ξ:ℝ):ℂ) • (A+Y) + r • Z))
      (d + (ξ * (A+X).trace.re + r.re * Z.trace.re)) := by
  have he : A+X - (((1-ξ:ℝ):ℂ) • (A+Y) + r • Z) =
      ((1-ξ:ℝ):ℂ) • (X-Y) + ((ξ:ℂ) • (A+X) - r • Z) := by
    rw [Complex.ofReal_sub,Complex.ofReal_one]
    module
  have hh : SplitCost ((ξ:ℂ) • (A+X) - r • Z) (ξ * (A+X).trace.re + r.re * Z.trace.re) := by
    refine ⟨_,_,hs.smul (show (0:ℂ) ≤ ξ from Complex.real_le_real.mpr hx),hz.smul hr,rfl,?_⟩
    rw [trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,Complex.mul_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,← (Complex.nonneg_iff.mp hr).2]
    simp
  rw [he]
  exact split_add (split_mono (split_scale h (sub_nonneg.mpr hx'))
    (mul_le_of_le_one_left hd (by linarith))) hh

theorem trim_scale_cost (A X Y Z : Sq J) (hs : (A+X).PosSemidef)
    (hz : Z.PosSemidef) {ξ : ℝ} (hx : 0 ≤ ξ) (hx' : ξ ≤ 1)
    {r : ℂ} (hr : 0 ≤ r) {d : ℝ} (hd : 0 ≤ d) (h : SplitCost (X-Y) d) :
    2 * halfTrace (A+X - (((1-ξ:ℝ):ℂ) • (A+Y) + r • Z)) ≤
      d + (ξ * (A+X).trace.re + r.re * Z.trace.re) := by
  exact split_trace_bound (trim_scale_split A X Y Z hs hz hx hx' hr hd h)

omit [DecidableEq U] in
theorem trim_trace_sum (D : U → CPMap I J) (hd : ∑ u, (D u).krausSum = 1)
    (ρ : Sq I) (hρ : IsQuantumState ρ) :
    ∑ u, ((D u).apply ρ).trace.re = 1 := by
  rw [← Complex.re_sum,← trace_sum]
  obtain ⟨Q,hQ,hq⟩ := trim_gather D
  rw [← hq,Q.apply_trace,hQ,hd,Matrix.one_mul,hρ.2,Complex.one_re]

theorem trim_instrument_cost (a : W → U) (M : U → CPMap I J) (P Q : W → CPMap I J)
    (V : U → CPMap B J) (Z : Sq B) (ρ : Sq I) (hz : IsQuantumState Z) (hρ : IsQuantumState ρ)
    (he : (∑ u, (M u).krausSum) + ∑ w, (P w).krausSum = 1)
    (hv : ∑ u, (V u).krausSum = 1)
    {d ξ : ℝ} (hd : 0 ≤ d) (hsize : Fintype.card W * d ≤ ξ)
    (hx : 0 ≤ ξ) (hx' : ξ ≤ 1) {r : ℂ} (hr : 0 ≤ r) (hr' : r.re ≤ 2*ξ)
    (h : ∀ w, SplitCost ((P w).apply ρ - (Q w).apply ρ) d) :
    ∑ u, 2 * halfTrace ((M u).apply ρ + ByTag a (fun w => (P w).apply ρ) u -
      (((1-ξ:ℝ):ℂ) • ((M u).apply ρ + ByTag a (fun w => (Q w).apply ρ) u) +
        r • (V u).apply Z)) ≤ 4*ξ := by
  obtain ⟨D,hD,h₁⟩ := trim_pair_tags a M P
  have hs := trim_trace_sum D (hD.trans he) ρ hρ
  simp_rw [h₁] at hs
  have hc (u : U) := trim_scale_cost ((M u).apply ρ) (ByTag a (fun w => (P w).apply ρ) u)
    (ByTag a (fun w => (Q w).apply ρ) u) ((V u).apply Z)
    (by rw [← h₁]; exact (D u).apply_posSemidef hρ.1)
    ((V u).apply_posSemidef hz.1) hx hx' hr
    (show 0 ≤ ByTag a (fun _ => d) u by
      apply Finset.sum_nonneg
      intro w _
      split <;> first | exact hd | exact le_rfl)
    (trim_tag_cost a (fun w => (P w).apply ρ) (fun w => (Q w).apply ρ) h u)
  apply (sum_le_sum (fun u _ => hc u)).trans
  rw [sum_add_distrib,by_tag_sum,sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,
    ← mul_sum,← mul_sum,hs,trim_trace_sum V hv Z hz]
  linarith

end CentralTargetRates
