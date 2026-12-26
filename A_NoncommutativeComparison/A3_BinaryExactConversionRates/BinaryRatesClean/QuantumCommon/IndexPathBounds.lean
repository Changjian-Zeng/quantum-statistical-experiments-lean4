import QuantumCommon.IndexPath
import QuantumCommon.IndexEntireFramePath
import QuantumCommon.IndexOrderSelf

namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J}
    {F G : ℕ → ℕ → Prop} {r : ℝ} {i : τ}
    {l : List (τ × Set.Icc (0:ℝ) 1)} {M : Sq I} {N : Sq J}

theorem indexPath_exists (hx : ∀ k, (X k).PosSemidef) (i : τ)
    (l : List (τ × Set.Icc (0:ℝ) 1)) : ∃ M, IndexPath X i l M := by
  induction l with
  | nil => exact ⟨_,by rw [IndexPath]⟩
  | cons a l ih =>
    obtain ⟨j,s⟩ := a
    obtain ⟨P,hp⟩ := ih
    obtain ⟨Q,hq⟩ := hasMean_exists (indexPath_result_psd hp (hx i)) (hx j) s.val
    exact ⟨Q,by rw [IndexPath]; exact ⟨P,hp,hq⟩⟩

theorem indexPath_lower (h : IndexPath X i l M) {C : Sq I} (hc : C.PosSemidef)
    (hd : ∀ k, (X k - C).PosSemidef) : (M-C).PosSemidef := by
  induction l generalizing M with
  | nil => rw [IndexPath] at h; rw [h]; exact hd i
  | cons a l ih =>
    obtain ⟨j,s⟩ := a
    rw [IndexPath] at h
    obtain ⟨P,hp,hq⟩ := h
    exact indexMean_mono (indexMean_self hc s.val) hq s.property (ih hp) (hd j)

theorem indexPath_bounds (h : IndexPath X i l M) (hx : ∀ k, IsQuantumState (X k)) :
    M.trace.re ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨(Complex.nonneg_iff.mp (indexPath_result_psd h (hx i).1).trace_nonneg).1,?_⟩
  induction l generalizing M with
  | nil =>
    rw [IndexPath] at h
    rw [h,(hx i).2,Complex.one_re]
  | cons a l ih =>
    obtain ⟨j,s⟩ := a
    rw [IndexPath] at h
    obtain ⟨P,hp,hq⟩ := h
    have he := (Complex.nonneg_iff.mp (indexMean_upper hq s.property).trace_nonneg).1
    simp only [trace_sub,trace_add,trace_smul,smul_eq_mul,(hx j).2,mul_one,Complex.sub_re,
      Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at he
    have hb := mul_le_mul_of_nonneg_left (ih hp) (sub_nonneg.mpr s.property.2)
    linarith

end QuantumCommon
