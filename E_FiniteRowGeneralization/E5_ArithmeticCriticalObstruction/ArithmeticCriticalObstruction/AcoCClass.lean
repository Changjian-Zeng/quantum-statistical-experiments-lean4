import AcoCWord
import AcoCResidue

namespace ArithmeticCriticalObstruction
open Finset

variable {n p q l : ℕ}

theorem center_binom (k : ℕ) : 2^k ≤ Nat.choose (2*k) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*k.succ = (2*k+1).succ by omega,Nat.choose_succ_succ,
      Nat.choose_symm_of_eq_add (a := k.succ) (b := k) (by omega : 2*k+1 = k.succ + k),pow_succ]
    have hh := ih.trans (Nat.choose_le_choose k (Nat.le_add_right (2*k) 1))
    omega

theorem choose_min {a m : ℕ} (ha : a ≤ m) :
    2^min a (m-a) ≤ Nat.choose m a := by
  have h := (center_binom (min a (m-a))).trans
    (Nat.choose_le_choose _ (by omega : 2*min a (m-a) ≤ m))
  rcases le_total a (m-a) with hh|hh
  · rw [min_eq_left hh] at h ⊢
    exact h
  rw [min_eq_right hh,Nat.choose_symm ha] at h
  rwa [min_eq_right hh]

def replaceSpots (x : Word n) (s t : Finset (Fin n)) : Word n :=
  fun i => if i ∈ s then (decide (i ∈ t),false) else x i

theorem replace_weight (x : Word n) (s t : Finset (Fin n)) (hs : s ⊆ spots x) (ht : t ⊆ s)
    (u : ℝ) (h : (t.card:ℝ) = s.card*u) :
    weight u (replaceSpots x s t) = weight u x := by
  have h₁ : (∑ i ∈ s, pos u (x i)) = s.card*u := by
    simp_rw [sum_congr rfl (fun i hi => congrArg (pos u) (mem_filter.mp (hs hi)).2)]
    simp [special,pos]
  have h₂ : (∑ i ∈ s, pos u (replaceSpots x s t i)) = (t.card:ℝ) := by
    refine Eq.trans (sum_congr rfl (fun i hi => show pos u (replaceSpots x s t i) =
      if i ∈ t then 1 else 0 by simp [replaceSpots,pos,hi])) ?_
    rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr ht]
  unfold weight
  rw [← sum_add_sum_compl s,← sum_add_sum_compl s (fun i => pos u (x i)),h₁,h₂,h]
  congr 1
  exact sum_congr rfl fun i hi => by simp [replaceSpots,mem_compl.mp hi]

theorem class_card (hq : 0 < q) (hp : p ≤ q) (S : Finset (Word n))
    (hs : ∀ x ∈ S, ∀ y, weight ((p:ℝ)/q) y = weight ((p:ℝ)/q) x → y ∈ S)
    {x : Word n} (hx : x ∈ S) {d : ℕ} (hd : q*d ≤ (spots x).card) :
    2^min (p*d) (q*d-p*d) ≤ S.card := by
  obtain ⟨s,hsub,hcard⟩ := exists_subset_card_eq hd
  refine (choose_min (Nat.mul_le_mul_right d hp)).trans ?_
  rw [← hcard,← card_powersetCard]
  apply card_le_card_of_injOn (replaceSpots x s)
  · intro t ht
    obtain ⟨ht,he⟩ := mem_powersetCard.mp ht
    refine hs x hx _ (replace_weight x s t hsub ht _ ?_)
    rw [hcard,he]
    push_cast
    have hq' : (q:ℝ) ≠ 0 := by positivity
    field_simp
  intro t ht r hr he
  obtain ⟨ht,_⟩ := mem_powersetCard.mp ht
  obtain ⟨hr,_⟩ := mem_powersetCard.mp hr
  ext i
  by_cases hi : i ∈ s
  · simpa [replaceSpots,hi] using congrFun he i
  exact iff_of_false (fun h => hi (ht h)) (fun h => hi (hr h))

theorem many_equal (hq : 2 ≤ q) (hlo : q ≤ 3*p) (hhi : 3*p ≤ 2*q) (hf : feasible p q n)
    (S : Finset (Word n))
    (hs : ∀ x ∈ S, ∀ y, weight ((p:ℝ)/q) y = weight ((p:ℝ)/q) x → y ∈ S)
    {x : Word n} (hx : x ∈ S) (hl : 128*l ≤ n) (hxl : free x < l) :
    ∃ k : ℕ, n ≤ 8*k ∧ 2^k ≤ S.card := by
  let K := (spots x).card
  let d := K/q
  have hn := feasible_lower (by omega : 0 < q) (by omega : 0 < n) hf
  have he : free x + K = n := free_add x
  have hk : q ≤ K := by omega
  have hm : q*d ≤ K := Nat.mul_div_le _ _
  have hq' : 0 < q := by omega
  have hu : q*d+K%q = K := Nat.div_add_mod _ _
  have hv := Nat.mod_lt K hq'
  have hd : 1 ≤ d := (Nat.le_div_iff_mul_le hq').mpr (by simpa using hk)
  have hw := Nat.mul_le_mul_left q hd
  have ha := Nat.mul_le_mul_right d hlo
  have hb := Nat.mul_le_mul_right d hhi
  rw [mul_assoc] at ha
  rw [mul_assoc,mul_assoc] at hb
  refine ⟨_,?_,class_card hq' (by omega : p ≤ q) S hs hx hm⟩
  omega

end ArithmeticCriticalObstruction
