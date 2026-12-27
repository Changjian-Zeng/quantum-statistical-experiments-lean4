import ChMass
import ChFilter

namespace ChebyshevSelector
open Polynomial Finset Real
variable {m K L s n : ℕ}

variable {d u : ℕ} {c : ℕ → ℝ[X]} {A : ℝ}

def Cleared (K L u : ℕ) (c : ℕ → ℝ[X]) : Prop :=
  ∀ s < L, ∀ t : ℕ, s + u < t → t ≤ K → (c s).eval (t:ℝ) = 0

theorem step_clear {f g : ℝ[X]} (h : Cleared K L (u+1) c) (hf : f.eval (↑(u+1):ℝ) = 0) :
    Cleared K L u (After L c f g) := by
  intro s hs t ht hk
  have hz : (c s * Stay L f s).eval (t:ℝ) = 0 := by
    rw [eval_mul]
    by_cases he : t = s + (u+1)
    · apply mul_eq_zero_of_right
      rw [show Stay L f s = (f.comp (X - C (s:ℝ)))^2 from ite_eq_left hs,
        eval_pow,eval_comp,eval_sub,eval_X,eval_C,he,Nat.cast_add,add_sub_cancel_left,hf]
      norm_num
    · rw [h s hs t (by omega) hk,zero_mul]
  rw [eval_add,hz,zero_add]
  cases s with
  | zero => rfl
  | succ i =>
    dsimp only
    rw [eval_mul,eval_mul,h i (by omega) t (by omega) hk,zero_mul,zero_mul]

theorem start_rounds (hK : 0 < K) (hm : 2*K ≤ m) (hL : L < K) (B : ℕ) :
    ∃ c : ℕ → ℝ[X], Smooth m L (B * (2*FilterSteps m (K-L))) c ∧
    MassCap m K L c ((1/2)^B) := by
  obtain ⟨f,he,hb,hj,hs⟩ := warm_filter (show 0 < K-L by omega) (show K-L < m by omega)
  obtain ⟨g,hf⟩ := filter_pair (by omega : 0 < m) he hb
  induction B with
  | zero => simpa only [zero_mul,pow_zero] using seed m K L
  | succ B ih =>
    obtain ⟨c,hc,ha⟩ := ih
    rw [Nat.succ_mul,pow_succ]
    refine ⟨_,step_good hc hf hj,?_⟩
    have ht := mass_step hc hf hL.le (by positivity) ha (r := 1/4) (by
      intro x hx hu
      have hx' : (↑(K-L):ℝ) ≤ x := by rwa [Nat.cast_sub hL.le]
      have hn := abs_le.mp (hs x hx' hu)
      nlinarith [hn.1,hn.2])
    rwa [show (1/2:ℝ)^B*(1/2) = (1/4+1/4)*(1/2)^B by ring]

theorem clear_rounds (hm : K ≤ m) (hl : L ≤ K) (hu : u ≤ K)
    (hc : Smooth m L d c) (hA : 0 ≤ A) (ha : MassCap m K L c A) (he : Cleared K L u c) :
    ∃ b : ℕ → ℝ[X], Smooth m L (d + ∑ i ∈ range u, 2 * FilterSteps m (i+1)) b ∧
    MassCap m K L b ((1+1/4)^u*A) ∧ Cleared K L 0 b := by
  induction u generalizing c d A with
  | zero =>
    simp only [range_zero,sum_empty,add_zero,pow_zero,one_mul]
    exact ⟨_,hc,ha,he⟩
  | succ u ih =>
    obtain ⟨f,hf0,hb,hj,hf'⟩ := exact_filter (Nat.succ_pos u) (hu.trans hm)
    obtain ⟨g,hf⟩ := filter_pair (by omega : 0 < m) hf0 hb
    have ht := mass_step hc hf hl hA ha (r := 1) (by
      intro x hx hy
      have hkl : (L:ℝ) ≤ K := by exact_mod_cast hl
      have hn := abs_le.mp (hb x (by linarith) hy)
      nlinarith [hn.1,hn.2])
    have hnext := ih (by omega) (step_good hc hf hj) (by positivity) ht (step_clear he hf')
    rw [sum_range_succ,add_comm _ (2*FilterSteps m (u+1)),← add_assoc,pow_succ,mul_assoc]
    exact hnext

end ChebyshevSelector
