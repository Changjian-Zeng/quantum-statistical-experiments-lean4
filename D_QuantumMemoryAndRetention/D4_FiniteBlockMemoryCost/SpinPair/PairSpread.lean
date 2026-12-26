import PairBounds

noncomputable section
namespace SpinPair
open Real Finset
set_option maxHeartbeats 1400000

variable {W h j b w : ℕ} {c s u v : ℝ}

def squareSum (w : ℕ) := ∑ t ∈ range (w+1), (profile w t)^2

theorem square_lower (hw : w = 4*W) :
    (W:ℝ)^9 ≤ squareSum w := by
  let S := (range W).image (fun i => W+i)
  have sub : S ⊆ range (w+1) := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    have := mem_range.mp hi
    exact mem_range.mpr (by omega)
  have size : S.card = W := by
    unfold S
    rw [card_image_of_injective _ (by intro i j h; exact Nat.add_left_cancel h),card_range]
  have e : (W:ℝ)^9 = ∑ _t ∈ S, ((W:ℝ)^4)^2 := by
    rw [sum_const,size,nsmul_eq_mul]
    ring
  rw [e,squareSum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _))
  apply sum_le_sum
  intro t ht
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  have h₀ : (W:ℝ) ≤ ((W+i:ℕ):ℝ) := by exact_mod_cast (show W ≤ W+i by omega)
  have h₁ : (W:ℝ) ≤ (w:ℝ)-((W+i:ℕ):ℝ) := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show W+(W+i) ≤ w by have := mem_range.mp hi; omega)
  apply pow_le_pow_left₀ (by positivity)
  rw [profile,envelope,show (W:ℝ)^4 = W*W*W*(W:ℝ) by push_cast; ring]
  have l : (W:ℝ) ≤ ((W+i:ℕ):ℝ)+1 := by linarith
  have k : (W:ℝ) ≤ (w:ℝ)+1-((W+i:ℕ):ℝ) := by linarith
  have k₀ : 0 ≤ (w:ℝ)-((W+i:ℕ):ℝ) := (Nat.cast_nonneg _).trans h₁
  have k₁ : 0 ≤ (w:ℝ)+1-((W+i:ℕ):ℝ) := (Nat.cast_nonneg _).trans k
  gcongr

def spread (u v : ℝ) := 5*(response u v)^2*4^10

theorem spread_bound (hc : 0 < c) (hs : 0 < s) (un : c^2+s^2=1)
    (hu : 0 < u) (hv : 0 < v) (h₀ : u^2+v^2=1)
    (hw : w = 4*W) (wp : 1 ≤ W) (le : (h:ℝ) ≤ (w:ℝ)^3)
    (hb : 0 < b) (hf : b+w < h) (lo : (h:ℝ)*u^2 ≤ b) (hi : (b:ℝ) ≤ h*u^2+1) :
    ∑ j : Fin (h+1), ((((j.val:ℝ)-h*((s*v-c*u)^2))*
      expansion c s h j.val b w (profile w))^2) ≤
      spread u v * W^2 * squareSum w := by
  rw [spectral_variance un hb hf]
  have hp : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h by omega)
  have w₀ : 1 ≤ (w:ℝ) := by exact_mod_cast (show 1 ≤ w by omega)
  have b₀ : 1 ≤ (b:ℝ) := by exact_mod_cast hb
  have l : (b:ℝ)+w ≤ h := by exact_mod_cast hf.le
  have sz : (w:ℝ)+1 ≤ 5*W := by exact_mod_cast (show w+1 ≤ 5*W by omega)
  have r : 0 ≤ spread u v := by unfold spread; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left (square_lower hw) (by positivity))
  apply le_trans (b := ∑ _t ∈ range (w+1), (response u v*(w:ℝ)^5)^2)
  · refine sum_le_sum fun t ht => ?_
    have a : (t:ℝ) ≤ w := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp ht)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (packet_bound hc hs un hu hv h₀ hp
      w₀ le b₀ l lo hi (by positivity) a) 2
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  apply (mul_le_mul_of_nonneg_right sz (sq_nonneg _)).trans_eq
  rw [hw,Nat.cast_mul,Nat.cast_ofNat,spread]
  ring

def clipped (y r : ℝ) (V : Fin (h+1) → ℝ) (i : Fin (h+1)) : ℝ :=
  if (i.val:ℝ) ≤ h*y+r then V i else 0

theorem projection {r y ε T : ℝ} {V : Fin (h+1) → ℝ}
    (hr : 0 < r) (hs : ∑ j, (V j)^2 = T)
    (tail : ∑ j, (((j.val:ℝ)-h*y)*V j)^2 ≤ ε*r^2*T) :
    (1-ε)*T ≤ ∑ j, (clipped y r V j)^2 ∧ (∑ j, (clipped y r V j)^2) ≤ T ∧
      ∀ j, V j * clipped y r V j = (clipped y r V j)^2 := by
  have p (j : Fin (h+1)) : r^2*((V j)^2 - (clipped y r V j)^2) ≤
      (((j.val:ℝ)-h*y)*V j)^2 := by
    unfold clipped
    split
    · simp [sq_nonneg]
    · rename_i h
      rw [zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le (by linarith) _) (sq_nonneg _)
  have g := (sum_le_sum (s:=univ) (fun j _ => p j)).trans tail
  rw [← mul_sum,sum_sub_distrib,hs] at g
  refine ⟨le_of_mul_le_mul_left (by linarith only [g]) (sq_pos_of_pos hr),?_,?_⟩
  · rw [← hs]
    apply sum_le_sum
    intro j _
    unfold clipped
    split <;> simp [sq_nonneg]
  · intro j
    unfold clipped
    split <;> simp [sq]

end SpinPair
