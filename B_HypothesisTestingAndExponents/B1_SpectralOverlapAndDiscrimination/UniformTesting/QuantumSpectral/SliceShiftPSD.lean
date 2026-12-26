import QuantumSpectral.SlicePSD
import QuantumSpectral.StrictWindow

/-! Translating both error exponents by the same amount rescales the minimax value. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder

variable {m : ℕ} {S R : Set (Space m)}
  (ks : IsCompact S) (kr : IsCompact R)
  (ns : S.Nonempty) (nr : R.Nonempty)
  (hs : ∀ X ∈ S, X.PosSemidef) (hr : ∀ Y ∈ R, Y.PosSemidef)

include ks kr ns nr hs hr
private theorem shift_loss_bound (d r δ : ℝ) (n : ℕ) :
    blockLoss S R (d+δ) (r+δ) n ≤ scale δ n * blockLoss S R d r n := by
  have ps := positive_left (rootAt (d+δ) '' S) n
  have pr := positive_right (rootAt (r+δ) '' R) n
  rw [left_root_psd S hs] at ps
  rw [right_root_psd R hr] at pr
  obtain ⟨T,ht,h⟩ := block_optimal_psd ks kr ns nr hs hr d r n
  refine Allows.loss_le ps pr (ns.image _) (nr.image _) ⟨T,ht,?_⟩
  rintro _ ⟨X,hX,rfl⟩ _ ⟨Y,hY,rfl⟩
  have l : (scale d n : ℂ) • matTensorPow X n ∈ blockRows S d n := ⟨X,hX,rfl⟩
  have u : (scale r n : ℂ) • matTensorPow Y n ∈ blockRows R r n := ⟨Y,hY,rfl⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h _ l _ u) (scale_pos δ n).le)
  simp only [risk,scale_plus,Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact le_of_eq (by ring)

theorem shift_block_loss_psd (d r δ : ℝ) (n : ℕ) :
    blockLoss S R (d+δ) (r+δ) n = scale δ n * blockLoss S R d r n := by
  refine le_antisymm (shift_loss_bound ks kr ns nr hs hr d r δ n) ?_
  have h := shift_loss_bound ks kr ns nr hs hr (d+δ) (r+δ) (-δ) n
  rw [add_neg_cancel_right,add_neg_cancel_right] at h
  have h' := mul_le_mul_of_nonneg_left h (scale_pos δ n).le
  rwa [← mul_assoc,← scale_plus,add_neg_cancel,
    show scale 0 n = 1 by simp [scale],one_mul] at h'

end QuantumSpectral

#print axioms QuantumSpectral.shift_block_loss_psd
