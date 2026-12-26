import QuantumCommon.ArcSlackProduct
import QuantumCommon.ArcSlackBlock

/-! The logarithmic coefficients add under rowwise tensor products. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory Filter Topology
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 700000

variable {x y h k δ : ℝ}

private theorem arcSlack_scalar_margin (hd : 0 < δ) (a b : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ t^2 * (δ/2 + t*a + t^2*b) := by
  have hc : Continuous (fun t : ℝ => δ/2 + t*a + t^2*b) := by fun_prop
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < δ/2 + t*a + t^2*b :=
    (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).eventually
      (lt_mem_nhds (by simp; positivity))
  exact hp.mono fun t ht => mul_nonneg (sq_nonneg t) ht.le

private theorem arcSlack_scalar_product (hd : 0 < δ) (x y h k : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      1+t*(x+y)+t^2*(h+k+x*y-δ) ≤
        (1+t*x+t^2*(h-δ/4))*(1+t*y+t^2*(k-δ/4)) ∧
      (1+t*x+t^2*(h+δ/4))*(1+t*y+t^2*(k+δ/4)) ≤
        1+t*(x+y)+t^2*(h+k+x*y+δ) := by
  filter_upwards [arcSlack_scalar_margin hd (x*(k-δ/4)+y*(h-δ/4)) ((h-δ/4)*(k-δ/4)),
    arcSlack_scalar_margin hd (-(x*(k+δ/4)+y*(h+δ/4))) (-((h+δ/4)*(k+δ/4)))]
    with t hl hu
  constructor
  · apply sub_nonneg.mp
    convert hl using 1
    ring
  · apply sub_nonneg.mp
    convert hu using 1
    ring

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {V : Fin 3 → Sq I} {W : Fin 3 → Sq J}

omit [DecidableEq I] [DecidableEq J] in
private theorem arcSlack_trace_product {A : Sq I} (ha : A.PosSemidef) (B : Sq J) :
    (A ⊗ₖ B).trace.re = A.trace.re * B.trace.re := by
  rw [trace_kronecker,Complex.mul_re,← (Complex.nonneg_iff.mp ha.trace_nonneg).2,
    zero_mul,sub_zero]

theorem arcSlack_tensor (ha : ArcScores V x h) (hb : ArcScores W y k) :
    ArcScores (fun i => V i ⊗ₖ W i) (x+y) (h+k+x*y) := by
  intro δ hd
  have hd' : 0 < δ/4 := by positivity
  filter_upwards [ha (δ/4) hd',hb (δ/4) hd',arcSlack_scalar_product hd x y h k,
      arcSlackRate_pos (x+y) (h+k+x*y-δ),arcSlackRate_pos x (h+δ/4),
      arcSlackRate_pos y (k+δ/4)] with t ht hs he hp hq hr
  obtain ⟨L,M,f,hf,hl,hm,hx⟩ := ht
  obtain ⟨U,N,g,hg,hu,hn,hy⟩ := hs
  have h₁ := he.1
  have h₂ := he.2
  rw [← hl,← hu,← arcSlack_trace_product hf.1] at h₁
  rw [← hm,← hn,← arcSlack_trace_product hf.2.1] at h₂
  have h₃ : 0 < (M ⊗ₖ N).trace.re := by
    rw [arcSlack_trace_product hf.2.1,hm,hn]
    exact mul_pos hq hr
  obtain ⟨A,B,hb,ea,eb⟩ := arcSlack_band_adjust (arcSlack_band_product hf hg) hp h₁ h₃ h₂
  exact ⟨A,B,_,hb,ea,eb,fun z ht hz => indexPath_tensor (hx z ht hz) (hy z ht hz)⟩

theorem arcSlack_tensor_log {a b : ℝ} (hv : ∀ i, IsQuantumState (V i))
    (hw : ∀ i, IsQuantumState (W i)) (ha : ArcScores V x h) (hb : ArcScores W y k)
    (hc : ArcScores (fun i => V i ⊗ₖ W i) a b) :
    a = x+y ∧ b-a^2/2 = (h-x^2/2) + (k-y^2/2) := by
  have ht (i : Fin 3) : IsQuantumState (V i ⊗ₖ W i) :=
    ⟨(hv i).1.kronecker (hw i).1,by rw [trace_kronecker,(hv i).2,(hw i).2,one_mul]⟩
  obtain ⟨ea,eb⟩ := arcSlack_unique ht hc (arcSlack_tensor ha hb)
  exact ⟨ea,by rw [ea,eb]; ring⟩

end QuantumCommon
