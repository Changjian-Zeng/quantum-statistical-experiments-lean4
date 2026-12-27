import Mathlib

namespace FixedCatalystBridge
open Finset

def sylvester (a b : ℕ) := ((a-1)*(b-1)+a.gcd b-1)/2

theorem internal_multiples {a b : ℕ} (hb : 0 < b) :
    #{r ∈ Ico 1 b | b ∣ a*r} = a.gcd b - 1 := by
  let g := a.gcd b
  let d := b/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right a hb
  have eg : d*g = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have hd : 0 < d := Nat.pos_of_ne_zero fun e => by rw [e,zero_mul] at eg; omega
  have eq : ∀ r, b ∣ a*r ↔ d ∣ r := by
    intro r
    have ea : g*(a/g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
    constructor
    · intro h
      apply (Nat.coprime_div_gcd_div_gcd hg).symm.dvd_of_dvd_mul_left
      apply (Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_right a b) hg).mpr
      rw [← mul_assoc,ea]
      exact h
    rintro ⟨k,rfl⟩
    use a/g*k
    calc
      a*(d*k) = (g*(a/g))*(d*k) := by rw [ea]
      _ = d*g*(a/g*k) := by ring
      _ = b*(a/g*k) := by rw [eg]
  have hmem (r : ℕ) (hr : r ∈ Ico 1 b) (h : b ∣ a*r) : r/d ∈ Ico 1 g := by
    obtain ⟨k,rfl⟩ := (eq r).mp h
    rw [Nat.mul_div_cancel_left _ hd]
    obtain ⟨hl,hu⟩ := mem_Ico.mp hr
    rw [← eg] at hu
    exact mem_Ico.mpr ⟨Nat.pos_of_ne_zero fun e => by simp [e] at hl,
      (Nat.mul_lt_mul_left hd).mp hu⟩
  rw [← Nat.card_Ico 1 g]
  refine card_bij' (fun r _ => r/d) (fun k _ => d*k) ?_ ?_ ?_ ?_
  · intro r h
    exact hmem r (mem_filter.mp h).1 (mem_filter.mp h).2
  · intro k h
    obtain ⟨hl,hu⟩ := mem_Ico.mp h
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.mul_pos hd hl,
      (Nat.mul_lt_mul_of_pos_left hu hd).trans_eq eg⟩,(eq _).mpr (dvd_mul_right _ _)⟩
  · exact fun r h => Nat.mul_div_cancel' ((eq r).mp (mem_filter.mp h).2)
  · exact fun k _ => Nat.mul_div_cancel_left k hd

theorem floor_pair {a b r : ℕ} (ha : 0 < a) (hb : 0 < b) (hr : r ≤ b) :
    a*r/b + a*(b-r)/b = (a-1) + if b ∣ a*r then 1 else 0 := by
  have e : a*r + a*(b-r) = b*a := by rw [← mul_add,Nat.add_sub_of_le hr,mul_comm]
  have l := Nat.mod_lt (a*r) hb
  have u := Nat.mod_lt (a*(b-r)) hb
  have s := Nat.div_add_mod (a*r) b
  have t := Nat.div_add_mod (a*(b-r)) b
  let k := a*r/b + a*(b-r)/b
  have sum : b*k + a*r%b + a*(b-r)%b = b*a := by dsimp [k]; rw [mul_add]; omega
  have le : k ≤ a := (mul_le_mul_iff_right₀ hb).mp (by omega)
  have ge : a < k+2 := (Nat.mul_lt_mul_left hb).mp (by rw [mul_add,mul_two]; omega)
  by_cases h : b ∣ a*r
  · simp only [h, ↓reduceIte]
    have hh := Nat.mod_eq_zero_of_dvd h
    have lt : a < k+1 := (Nat.mul_lt_mul_left hb).mp (by rw [mul_add,mul_one]; omega)
    omega
  simp only [h, ↓reduceIte]
  have hh : a*r%b ≠ 0 := fun he => h (Nat.dvd_of_mod_eq_zero he)
  have lt : k < a := (Nat.mul_lt_mul_left hb).mp (by omega)
  omega

theorem sylvester_sum {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (∑ r ∈ Ico 1 b, a*r/b) = sylvester a b := by
  have rev : (∑ r ∈ Ico 1 b, a*(b-r)/b) = ∑ r ∈ Ico 1 b, a*r/b := by
    refine sum_nbij' (b-·) (b-·) ?_ ?_ ?_ ?_ (by intros; rfl) <;>
      intro i hi <;> simp only [mem_Ico] at * <;> omega
  have eq := sum_congr (s₁ := Ico 1 b) rfl
    (fun r hr => floor_pair ha hb (mem_Ico.mp hr).2.le)
  rw [sum_add_distrib,rev,sum_add_distrib,sum_const,Nat.card_Ico,smul_eq_mul,
    ← sum_filter, sum_const,internal_multiples hb, smul_eq_mul,mul_one,mul_comm (b-1)] at eq
  have := Nat.gcd_pos_of_pos_right a hb
  unfold sylvester
  omega

end FixedCatalystBridge
