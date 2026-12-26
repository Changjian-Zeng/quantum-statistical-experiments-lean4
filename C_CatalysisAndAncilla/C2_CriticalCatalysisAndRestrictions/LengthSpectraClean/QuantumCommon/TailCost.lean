import QuantumCommon.Realize

namespace QuantumCommon
open QuantumCat

/-- A period together with a certified start of the full progression. -/
structure LengthPeriod (S : AddSubmonoid ℕ) (g N : ℕ) : Prop where
  pos : 0 < g
  divides : ∀ n : ℕ, n ∈ S → g ∣ n
  full : ∀ n : ℕ, N ≤ n → g ∣ n → n ∈ S

variable {S : AddSubmonoid ℕ} {g N : ℕ}

theorem LengthPeriod.nontrivial (p : LengthPeriod S g N) : ∃ a ∈ S, 0 < a := by
  have h := Nat.le_mul_of_pos_left (N+1) p.pos
  exact ⟨_, p.full (g*(N+1)) (by omega) (dvd_mul_right _ _), by omega⟩

theorem LengthPeriod.cost (p : LengthPeriod S g N) (n : ℕ) (hn : N ≤ n) :
    minCatDim S n = g / Nat.gcd g n := by
  let b := Nat.gcd g n
  have hb : 0 < b := Nat.gcd_pos_of_pos_left _ p.pos
  have bd : b ∣ g := Nat.gcd_dvd_left _ _
  have eq : g / b * b = g := Nat.div_mul_cancel bd
  have hs := p.nontrivial
  apply le_antisymm
  · have hp : 0 < g / b := Nat.div_pos (Nat.le_of_dvd p.pos bd) hb
    apply minCatDim_le_of_mul_mem hp
    apply p.full
    · exact hn.trans (Nat.le_mul_of_pos_left n hp)
    · obtain ⟨x,hx⟩ := (Nat.gcd_dvd_right g n : b ∣ n)
      exact ⟨x, by rw [hx, ← mul_assoc, eq]⟩
  · let k := minCatDim S n
    have hd : g ∣ k * n := p.divides _ (minCatDim_mul_mem hs n)
    have he : g ∣ k * b := by
      unfold b
      rw [← Nat.gcd_mul_left]
      exact Nat.dvd_gcd (dvd_mul_left _ _) hd
    exact Nat.le_of_mul_le_mul_right (eq.le.trans
      (Nat.le_of_dvd (Nat.mul_pos (minCatDim_pos hs n) hb) he)) hb

theorem LengthPeriod.shift (p : LengthPeriod S g N) (n : ℕ) (hn : N ≤ n) :
    minCatDim S (n+g) = minCatDim S n := by
  rw [p.cost _ (by omega : N ≤ n + g), p.cost n hn, Nat.gcd_add_self_right]

theorem LengthPeriod.multiple_cost (p : LengthPeriod S g N) {h : ℕ} (hd : h ∣ g)
    (t : ℕ) (ht : N ≤ h + g*t) :
    minCatDim S (h+g*t) = g / h := by
  rw [p.cost _ ht, Nat.mul_comm g t, Nat.gcd_add_mul_right_right, Nat.gcd_eq_right hd]

end QuantumCommon
