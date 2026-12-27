import AcoCMatch

namespace ArithmeticCriticalObstruction
open Finset

variable {n p q l : ℕ}

theorem rational_shift {H : ℝ} (hH : Irrational H) (a b : ℚ) (i j : ℕ)
    (h : (a:ℝ) + i*H = b + j*H) : (a:ℝ) = b ∧ i = j := by
  by_cases he : i = j
  · subst i
    exact ⟨add_right_cancel h,rfl⟩
  have hh := hH.intCast_mul (show (i:ℤ)-j ≠ 0 by omega)
  exfalso
  apply hh.ne_rat (b-a)
  push_cast
  linarith

theorem full_witness_rational {t : ℝ} (hn : 0 < n)
    (x : Word n) (hw : weight t x = n*t) (hf : n ≤ free x) : ¬ Irrational t := by
  intro ht
  have h := free_add x
  obtain ⟨ha,_,hb⟩ := letter_counts x
  rw [weight_eq] at hw
  by_cases he : n = tags x
  · have hz : (ones x:ℝ) = 0 := by rw [← he] at hw; linarith
    have hz' : ones x = 0 := by exact_mod_cast hz
    omega
  have hh := ht.intCast_mul (show (n:ℤ)-tags x ≠ 0 by omega)
  apply hh.ne_rat (ones x)
  push_cast
  linarith

theorem feasible_of_positions {H : ℝ} (hH : Irrational H) (hq : 0 < q)
    (hp : 0 < p) (hc : p.Coprime q)
    (h : ∀ k ≤ n, ∃ (x : Word n) (i j : ℕ),
      weight ((p:ℝ)/q) x + i*H = k*((p:ℝ)/q) ∧
      weight ((p:ℝ)/q) x + j*H = k*((p:ℝ)/q) + k*H ∧ j ≤ i + free x) :
    feasible p q n := by
  apply feasible_of_witness hq hp hc
  intro k hk
  obtain ⟨x,i,j,hi,hj,hx⟩ := h k hk
  let a : ℚ := ones x + (p:ℚ)/q * tags x
  let b : ℚ := k*((p:ℚ)/q)
  have ha : (a:ℝ) = weight ((p:ℝ)/q) x := by simp [a,weight_eq]
  have hb : (b:ℝ) = k*((p:ℝ)/q) := by simp [b]
  have h0 := rational_shift hH a b i 0 (by rw [ha,hb]; simpa using hi)
  have h1 := rational_shift hH a b j k (by rwa [ha,hb])
  exact ⟨x,ha.symm.trans (h0.1.trans hb),by rw [h0.2,h1.2] at hx; omega⟩

end ArithmeticCriticalObstruction
