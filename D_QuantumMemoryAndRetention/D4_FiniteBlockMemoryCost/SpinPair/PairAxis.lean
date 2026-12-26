import PairDecay
import PairCenter

noncomputable section
namespace SpinPair
open Finset GroupSampling GroupWidth GroupDifference Real
set_option maxHeartbeats 1400000

structure Profile (n p : ℕ) (κ d δ J S T : ℝ) : Prop where
  size : 0 < n
  sharp : 0 < κ
  loss : 0 < d
  small : 0 < δ
  upper : δ ≤ 1
  gain : 0 < S
  sum : 1 ≤ J
  bound : 3 + 2/step (κ/2) d n p ≤ J
  scale : S^2 = J/δ
  tail : ∀ i : ℕ, T ≤ (i:ℝ) → S^4 * taper κ d n i ≤ 1

variable {κ d J S T α δ ε : ℝ} {M p n : ℕ}

theorem profile_of (hk : 0 < κ) (he : 0 < ε) (ha : 0 < α)
    (ht : 0 < δ) (hu : δ ≤ 1) (hn : 0 < n) (hp : 0 < p) (lo : ε/2*d ≤ (p:ℝ))
    (step_d : α/2 * cubeSide n ≤ d) (b : (n:ℝ)/d^3 ≤ (2/α)^3) :
    Profile n p κ d δ (total κ ε α) (scaleRoot κ ε α δ) (front κ ε α δ*cubeSide n) := by
  have s := total_ge hk he ha
  have j : 0 < total κ ε α := zero_lt_one.trans_le s
  have cp : 0 < cubeSide n := by unfold cubeSide; positivity
  have t : 0 < scaleRoot κ ε α δ := by unfold scaleRoot; positivity
  have hd := lt_of_lt_of_le (mul_pos (half_pos ha) cp) step_d
  exact ⟨hn,hk,hd,ht,hu,t,s,total_bound hk he ha hd (by positivity) hp lo b,
    sq_sqrt (by positivity),cutoff hk ha t hn step_d⟩

def Eligible (S T : ℝ) (f : Fin M → ℝ) := ∀ i,
  f i = 0 ∨ f i = S⁻¹ ∨ f i = S ∧ T ≤ (i.val:ℝ)

theorem Profile.axis {f : Fin M → ℝ} {L : Type} [Fintype L]
    (h : Profile n p κ d δ J S T) (hf : Eligible S T f)
    (i : Fin M) (v : L → ℂ)
    (b : ∑ k, ‖v k‖^2 ≤ exp (-(κ*d*sqrt ((i.val:ℝ)/n)))) :
    ∑ k, ‖(f i:ℂ)*v k‖^2 ≤ δ * fraction κ d n J i := by
  have s := h.gain
  have jp : 0 < J := zero_lt_one.trans_le h.sum
  have tp : 0 < taper κ d n i.val := exp_pos _
  have ta := taper_le h.sharp h.loss n i.val
  have e : exp (-(κ*d*sqrt ((i.val:ℝ)/n))) = taper κ d n i.val ^ 2 := by
    rw [taper,pow_two,← exp_add]; congr 1; ring
  have l : (f i)^2 * taper κ d n i.val ≤ (S^2)⁻¹ := by
    rcases hf i with t|t|⟨t,g⟩
    · rw [t,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul]; positivity
    · rw [t,inv_pow]; exact mul_le_of_le_one_right (by positivity) ta
    · rw [t,← one_div,le_div_iff₀ (by positivity)]
      exact le_trans (le_of_eq (by ring)) (h.tail _ g)
  simp only [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,← mul_sum]
  rw [e] at b
  apply le_trans (mul_le_mul_of_nonneg_left b (sq_nonneg _))
  rw [pow_two (taper _ _ _ _),← mul_assoc,fraction]
  apply le_trans (mul_le_mul_of_nonneg_right l tp.le)
  rw [h.scale]
  field_simp
  exact le_rfl

def outside (S T : ℝ) {M : ℕ} (i : Fin M) := if (i.val:ℝ) < T then 0 else S
def inside (S T : ℝ) {M : ℕ} (i : Fin M) := if (i.val:ℝ) < T then S⁻¹ else 0

theorem far_eligible (M : ℕ) (S T : ℝ) : Eligible S T (outside (M:=M) S T) := by
  intro i
  unfold outside
  split
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨rfl,le_of_not_gt (by assumption)⟩)

theorem near_eligible (M : ℕ) (S T : ℝ) : Eligible S T (inside (M:=M) S T) := by
  intro i
  unfold inside
  split <;> simp

end SpinPair
