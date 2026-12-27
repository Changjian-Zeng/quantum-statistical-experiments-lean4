import AcoCCount
import AcoCClass
import AcoCMatch

namespace ArithmeticCriticalObstruction
open Finset

variable {n p q l : ℕ}

theorem small_tail (hq : 2 ≤ q) (hlo : q ≤ 3*p) (hhi : 3*p ≤ 2*q) (hf : feasible p q n)
    (S : Finset (Word n))
    (hs : ∀ x ∈ S, ∀ y, weight ((p:ℝ)/q) y = weight ((p:ℝ)/q) x → y ∈ S)
    (hl : 0 < l) (h : 128*l ≤ n) :
    (∑ x ∈ S, ∑ s ∈ (spots x).powerset, if l ≤ s.card then retention x s else 0) ≤
      ((S.filter (fun x => l ≤ free x)).card:ℝ) := by
  have hg := gamma_bounds
  have hb : ((S.filter (fun x => free x < l)).card:ℝ) ≤ (S.card:ℝ)*(1-gamma)^n := by
    by_cases he : ∃ x ∈ S, free x < l
    · obtain ⟨x,hx,hxl⟩ := he
      obtain ⟨k,hk,hc⟩ := many_equal hq hlo hhi hf S hs hx h hxl
      exact (free_count S l).trans ((small_scale h hk).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (pow_nonneg (by linarith) _)))
    have hz : S.filter (fun x => free x < l) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      exact he ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
    rw [hz,card_empty,Nat.cast_zero]
    exact mul_nonneg (by positivity) (pow_nonneg (by linarith) _)
  have hid := card_filter_add_card_filter_not (s := S) (fun x => l ≤ free x)
  simp only [not_le] at hid
  have hh := congrArg (Nat.cast (R := ℝ)) hid
  rw [Nat.cast_add] at hh
  refine (sum_le_sum (s := S) (fun x _ => retention_complement x l hl)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  nlinarith

theorem large_scale (h : n ≤ 128*l) :
    (4:ℝ)^n * (2^n*gamma^l) ≤ 1 := by
  rw [gamma_eq,← pow_mul,inv_pow,← mul_assoc,← mul_pow,mul_inv_le_iff₀ (by positivity),
    one_mul,show (4:ℝ)*2 = 2^3 by norm_num,← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem large_tail (hq : 0 < q) (hp : p ≤ q) (hf : feasible p q n)
    (S : Finset (Word n))
    (hs : ∀ x ∈ S, ∀ y, weight ((p:ℝ)/q) y = weight ((p:ℝ)/q) x → y ∈ S) (h : n ≤ 128*l) :
    (∑ x ∈ S, ∑ s ∈ (spots x).powerset, if l ≤ s.card then retention x s else 0) ≤
      ((S.filter (fun x => l ≤ free x)).card:ℝ) := by
  by_cases he : ∃ x ∈ S, l ≤ (spots x).card
  · obtain ⟨x,hx,hk⟩ := he
    obtain ⟨y,hy,hy'⟩ := match_of_feasible hq hp hf x
    have hn : 1 ≤ (S.filter (fun x => l ≤ free x)).card :=
      card_pos.mpr ⟨y,mem_filter.mpr ⟨hs x hx y hy,hk.trans hy'⟩⟩
    have hcard : S.card ≤ 4^n := by
      have h4 : Fintype.card Flag = 4 := by simp [Flag]
      simpa only [Word,Fintype.card_fun,h4,Fintype.card_fin] using card_le_univ S
    refine (sum_le_sum (s := S) (fun x _ => retention_cap x l)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine le_trans ?_ ((large_scale h).trans (by exact_mod_cast hn))
    have hg := gamma_bounds.1
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hz (x : Word n) (hx : x ∈ S) (s : Finset (Fin n)) (hs' : s ∈ (spots x).powerset) :
      ¬ l ≤ s.card := fun h' => he ⟨x,hx,h'.trans (card_le_card (mem_powerset.mp hs'))⟩
  refine le_trans (le_of_eq (sum_eq_zero (fun x hx => sum_eq_zero (fun s hs' =>
    ite_eq_right (hz x hx s hs'))))) (by positivity)

theorem tail_dominance (hq : 2 ≤ q) (hlo : q ≤ 3*p) (hhi : 3*p ≤ 2*q) (hf : feasible p q n)
    (S : Finset (Word n))
    (hs : ∀ x ∈ S, ∀ y, weight ((p:ℝ)/q) y = weight ((p:ℝ)/q) x → y ∈ S)
    (l : ℕ) (hl : 0 < l) :
    (∑ x ∈ S, ∑ s ∈ (spots x).powerset, if l ≤ s.card then retention x s else 0) ≤
      ((S.filter (fun x => l ≤ free x)).card:ℝ) := by
  rcases le_total (128*l) n with hh|hh
  · exact small_tail hq hlo hhi hf S hs hl hh
  exact large_tail (by omega) (by omega) hf S hs hh

end ArithmeticCriticalObstruction
