import CtMartSample

namespace CentralTargetRates
open Finset QuantumCommon
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] {m k : ℕ}

omit [DecidableEq D] in
theorem mask_weight (q : D → ℝ) (A : Set D) (b : Finset (Fin m)) :
    (∑ w : Fin m → D with ActiveMask A w = b, law q m w) =
      (∑ x, if x ∈ A then q x else 0)^b.card *
      (∑ x, if x ∉ A then q x else 0)^bᶜ.card := by
  let r (i : Fin m) (x : D) := if (i ∈ b ↔ x ∈ A) then q x else 0
  have hx (w : Fin m → D) : (∏ i, r i (w i)) =
      if ActiveMask A w = b then law q m w else 0 := mask_product q A b w
  rw [sum_filter,← sum_congr rfl (fun w _ => hx w), ← Fintype.prod_sum r,
    ← prod_mul_prod_compl b (fun i => ∑ x, r i x), ← prod_const,← prod_const]
  congr 1
  · exact prod_congr rfl fun i hi => by simp [r,hi]
  · exact prod_congr rfl fun i hi => by simp [r,mem_compl.mp hi]

omit [DecidableEq D] in
theorem rare_bound (q : D → ℝ) (hq : ∀ x, 0 ≤ q x) (hs : ∑ x, q x = 1)
    (A : Set D) {ε : ℝ} (he : (∑ x, if x ∉ A then q x else 0) ≤ ε)
    (l : ℕ) (F : (Fin m → D) → Prop) [DecidablePred F]
    (h : ∀ w, F w → l ≤ (ActiveMask Aᶜ w).card) :
    (∑ w : Fin m → D, if F w then law q m w else 0) ≤ (2:ℝ)^m * ε^l := by
  let s := ∑ x, if x ∈ Aᶜ then q x else 0
  let t := ∑ x, if x ∉ Aᶜ then q x else 0
  have hs' : s ≤ ε := he
  have h0 : 0 ≤ s := sum_nonneg fun x _ => by split; exact hq _; exact le_rfl
  have h1 : 0 ≤ t := sum_nonneg fun x _ => by split; exact hq _; exact le_rfl
  have ht : s + t = 1 := by
    unfold s t
    rw [← sum_add_distrib,← hs]
    exact sum_congr rfl fun x _ => by by_cases h : x ∈ Aᶜ <;> simp only [h,ite_true,not_true,
      ite_false,not_false_eq_true,add_zero,zero_add]
  let B (w : Fin m → D) := ActiveMask Aᶜ w
  rw [← sum_fiberwise univ B, ← show (Fintype.card (Finset (Fin m)) : ℝ) = 2^m by
    simp [Fintype.card_finset],← card_univ,← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun b _ => ?_
  by_cases hb : l ≤ b.card
  · calc
      _ ≤ ∑ w : Fin m → D with B w = b, law q m w := by
        refine sum_le_sum fun w _ => ?_
        split
        · exact le_rfl
        · exact law_nonneg q m hq w
      _ = s ^ b.card * t ^ bᶜ.card := by simpa [s,t,B] using mask_weight q Aᶜ b
      _ ≤ s ^ b.card := mul_le_of_le_one_right (pow_nonneg h0 _) (pow_le_one₀ h1 (by linarith))
      _ ≤ s ^ l := pow_le_pow_of_le_one h0 (by linarith) hb
      _ ≤ ε ^ l := pow_le_pow_left₀ h0 hs' _
  · have hz (w : Fin m → D) (hw : B w = b) : ¬F w := fun e => hb (hw ▸ h w e)
    rw [sum_eq_zero (fun w hw => by simp [hz w (mem_filter.mp hw).2])]
    exact pow_nonneg (h0.trans hs') _

theorem main_failure (q : D → ℝ) (hq : ∀ x, 0 ≤ q x) (hs : ∑ x, q x = 1)
    (A : Set D) {ε : ℝ} (he : (∑ x, if x ∉ A then q x else 0) ≤ ε) :
    1 - (∑ w : Fin m → D, if MainWord A k w then law q m w else 0) ≤
      (2:ℝ)^m * ε^(m-k) := by
  have hh (w : Fin m → D) (hw : ¬ MainWord A k w) :
      m-k ≤ (ActiveMask Aᶜ w).card := by
    have hu := card_filter_add_card_filter_not (s := univ) (fun j => w j ∈ A)
    rw [card_univ,Fintype.card_fin] at hu
    unfold MainWord at hw
    simp only [Set.mem_compl_iff]
    omega
  have h := rare_bound q hq hs A he (m-k) (fun w : Fin m → D => ¬ MainWord A k w) hh
  have heq : (∑ w : Fin m → D, if MainWord A k w then law q m w else 0) +
      (∑ w : Fin m → D, if ¬ MainWord A k w then law q m w else 0) = 1 := by
    rw [← sum_add_distrib, ← law_sum q m hs]
    exact sum_congr rfl fun w _ => by by_cases e : MainWord A k w <;> simp [e]
  linarith only [h,heq]

end CentralTargetRates
