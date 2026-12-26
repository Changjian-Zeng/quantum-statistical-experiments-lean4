import QuantumCommon.IndexPath
import QuantumCommon.IndexOrderMono

/-! Data processing for an ordered sequence of geometric means. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1400000

variable {I J K τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] {X : τ → Sq I} {Y : τ → Sq J}
    {i : τ} {l : List (τ × Set.Icc (0:ℝ) 1)} {M : Sq I} {N : Sq J} {n m : ℕ}

theorem indexPath_result_psd (h : IndexPath X i l M) (hx : (X i).PosSemidef) :
    M.PosSemidef := by
  cases l with
  | nil =>
    rw [IndexPath] at h
    rwa [h]
  | cons a l =>
    obtain ⟨j,s⟩ := a
    rw [IndexPath] at h
    obtain ⟨_,_,hg⟩ := h
    exact indexMean_psd hg

/-- A positive linear map transports the nested means in the matrix order.
The same map transports every leaf, including repeated visits to one row. -/
theorem indexPath_data (h : IndexPath X i l M) (g : IndexPath Y i l N)
    (T : Sq I →ₗ[ℂ] Sq J) (hp : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (he : ∀ j, T (X j) = Y j) : (N - T M).PosSemidef := by
  induction l generalizing M N with
  | nil =>
    rw [IndexPath] at h g
    rw [h,g,he,sub_self]
    exact PosSemidef.zero
  | cons a l ih =>
    obtain ⟨j,s⟩ := a
    rw [IndexPath] at h g
    obtain ⟨A,hA,hM⟩ := h
    obtain ⟨B,hB,hN⟩ := g
    have hf : A.PosSemidef ∧ (X j).PosSemidef := by
      obtain ⟨V,a,b,_,ha,hb,ea,eb,_⟩ := hM
      rw [ea,eb]
      exact ⟨pairField_psd V ha, pairField_psd V hb⟩
    obtain ⟨P,hP⟩ := hasMean_exists (hp _ hf.1) (hp _ hf.2) s.val
    have h₁ := hasMean_data T hp hM hP s.property
    have h₂ := indexMean_mono hP hN s.property (ih hA hB)
      (by rw [he,sub_self]; exact PosSemidef.zero)
    simpa only [sub_add_sub_cancel] using h₂.add h₁

theorem indexPath_exact (h : IndexPath X i l M) (g : IndexPath Y i l N)
    (ht : Exact X Y) : M.trace.re ≤ N.trace.re := by
  obtain ⟨T,he⟩ := ht
  have hd : (N - T.apply M).PosSemidef :=
    indexPath_data h g T.toLinearMap (fun _ hp => T.apply_posSemidef hp) he
  have hh := (Complex.nonneg_iff.mp hd.trace_nonneg).1
  rwa [trace_sub,T.apply_trace,Complex.sub_re,sub_nonneg] at hh

private theorem indexPath_real_trace (h : IndexPath X i l M) (hx : (X i).PosSemidef) :
    M.trace = (M.trace.re : ℂ) :=
  Complex.ext rfl (Complex.nonneg_iff.mp (indexPath_result_psd h hx).trace_nonneg).2.symm

/-- Only the initial rows need a positivity assumption, to include the empty path. -/
theorem indexPath_plain (h : IndexPath X i l M) (g : IndexPath Y i l N)
    (hx : (X i).PosSemidef) (hy : (Y i).PosSemidef) (ht : plainBlocks X Y n m) :
    M.trace.re ^ n ≤ N.trace.re ^ m := by
  have e := indexPath_exact (indexPath_power h n) (indexPath_power g m) ht
  rwa [tensorPowerMat_trace, tensorPowerMat_trace, indexPath_real_trace h hx,
    indexPath_real_trace g hy, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    Complex.ofReal_re, Complex.ofReal_re] at e

/-- Cancellation uses the same auxiliary path with positive trace on both sides. -/
theorem indexPath_fixed (h : IndexPath X i l M) (g : IndexPath Y i l N)
    (hx : (X i).PosSemidef) (hy : (Y i).PosSemidef)
    {D : τ → Sq K} {C : Sq K} (hd : IndexPath D i l C) (hc : 0 < C.trace.re)
    (ht : fixedBlocks X Y D n m) : M.trace.re ^ n ≤ N.trace.re ^ m := by
  have e := indexPath_exact (indexPath_tensor (indexPath_power h n) hd)
    (indexPath_tensor (indexPath_power g m) hd) ht
  apply (mul_le_mul_iff_left₀ hc).mp
  rwa [trace_kronecker, trace_kronecker, tensorPowerMat_trace, tensorPowerMat_trace,
    indexPath_real_trace h hx, indexPath_real_trace g hy, ← Complex.ofReal_pow,
    ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at e

end QuantumCommon
