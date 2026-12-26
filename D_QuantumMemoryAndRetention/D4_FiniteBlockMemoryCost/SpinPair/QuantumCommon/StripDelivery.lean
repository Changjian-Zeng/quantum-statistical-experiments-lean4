import QuantumCommon.StripOutput

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

variable {p q x y r a b ℓ V C c B M γ w t f A l j X : ℝ}
  {n m : ℕ} {J : ℝ → ℝ → ℝ}


theorem strip_attenuation {K δ : ℝ} (hK : 0 < K) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ A : ℝ, 0 ≤ A ∧ K*exp (-c*A) ≤ δ := by
  refine ⟨max 0 (log (K/δ)/c),le_max_left _ _,?_⟩
  have he := (div_le_iff₀ hc).mp (le_max_right (0:ℝ) (log (K/δ)/c))
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm δ,
    ← div_le_iff₀ hδ,← log_le_log_iff (div_pos hK hδ) (exp_pos _),log_exp]
  linarith

set_option maxHeartbeats 1500000 in
theorem strip_delivery {R : ℕ} {δ : ℝ}
    (hm : 0 < m) (hmn : m ≤ n) (hn : n ≤ 2*m) (hd : (n:ℝ)-m ≤ w)
    (hw : 1 ≤ w) (hv : 0 < V) (hv' : 2/w^2 ≤ V)
    (hS : 4*V ≤ n/w^3)
    (ht : stripInner V w (t/n)) (hf : stripInner V w (f/n))
    (hC : 0 < C) (hr : stripRegular V C c w J)
    (hM : 0 < M) (hB : 0 < B) (hX : B*stripSignal n w (J (t/n) (f/n)) ≤ X)
    (hgate : ∀ t f : ℝ, t ≤ n*V-n/w^2/2 → f ≤ n*V-n/w^2/2 →
      bandMargin m p q x y t f (bandWidth a b ℓ w))
    (ho : stripOutput p q x y a b ℓ V M γ w J m)
    (hg : 0 < γ) (hA : 0 ≤ A) (hA' : 2*A ≤ n/w^3)
    (hR : (R:ℝ) ≤ n/w^2/2) (hwR : C*((R:ℝ)+R) ≤ w)
    (hwC : C/w ≤ 1/4)
    (hδ : stripMultiple V C M B * exp 1 * exp (-c*A) ≤ δ) :
    let K := stripMultiple V C M B * exp 1
    bandTipTests m p q x y t f (A*w) (K*X) (δ*X) (K*X) (1/4) γ
      √((m:ℝ)*w) (bandWidth a b ℓ w) R ⌊(n:ℝ)/w^2/2⌋₊ := by
  intro K
  have hw' : 0 < w := by linarith
  have hU := strip_multiple_pos hM hB C V
  have hK : 0 < K := mul_pos hU (exp_pos _)
  have hx : 0 < X := (mul_pos hB
    (strip_signal_pos (by exact_mod_cast hm.trans_le hmn : (0:ℝ) < n) hw' _)).trans_le hX
  have hR' : C/w*((R:ℝ)+R) ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hw',one_mul]
    exact hwR
  have h₀ : 2*(0:ℝ) ≤ n/w^3 := by rw [mul_zero]; positivity
  have small (A : ℝ) (ha : 0 ≤ A) (ha' : 2*A ≤ n/w^3) (l : ℝ) (hl : 0 ≤ l) (hl' : l ≤ R) (k : Fin (m/2+1)) :
      bandTipValue m p q x y (t-A*w+l) (f+R) (bandWidth a b ℓ w) k ≤
        K*exp (-c*A)*X := by
    obtain ⟨z,hz⟩ := strip_transfer hm hmn hn hd hw hv hv' hS ht hf ha ha'
      hl (hl'.trans hR) (Nat.cast_nonneg _) hR hC hr hM hB hX hgate ho
    have h₁ := (hz k).trans (mul_le_of_le_one_right (by positivity)
      (source_gaussian_mem z _ k hg.le).2)
    apply h₁.trans
    apply mul_le_mul_of_nonneg_right _ hx.le
    have hsl := mul_le_mul_of_nonneg_left (add_le_add_left hl' (R:ℝ)) (div_pos hC hw').le
    unfold K
    rw [mul_assoc,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hU.le
  refine ⟨fun k => ?_,fun k => ?_,?_⟩
  · simpa only [zero_mul,sub_zero,mul_zero,exp_zero,mul_one] using small 0 le_rfl h₀ R (Nat.cast_nonneg R) le_rfl k
  · simpa only [add_zero] using (small A hA hA' 0 le_rfl (Nat.cast_nonneg R) k).trans (mul_le_mul_of_nonneg_right hδ hx.le)
  intro l hl j hj _
  have ht₀ : 0 ≤ (n:ℝ)/w^2/2 := by positivity
  have hh (i : ℕ) (hi : i < ⌊(n:ℝ)/w^2/2⌋₊+1) : (i:ℝ) ≤ n/w^2/2 :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ hi)).trans (Nat.floor_le ht₀)
  obtain ⟨z,hz⟩ := strip_transfer (A:=0) hm hmn hn hd hw hv hv' hS ht hf le_rfl h₀
    (Nat.cast_nonneg _) (hh l hl) (Nat.cast_nonneg _) (hh j hj) hC hr hM hB hX hgate ho
  simp only [zero_mul,sub_zero,mul_zero] at hz
  apply (band_overlap_iff (show 0 < K*X*exp (1/4*((l:ℝ)+j)) by positivity) hg (by positivity)).mp
  refine ⟨z,fun k => (hz k).trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)⟩
  rw [mul_right_comm K X]
  apply mul_le_mul_of_nonneg_right _ hx.le
  apply mul_le_mul _ _ (exp_pos _).le hK.le
  · exact le_mul_of_one_le_right hU.le (one_le_exp_iff.mpr zero_le_one)
  · exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right hwC (by positivity))

end QuantumCommon
