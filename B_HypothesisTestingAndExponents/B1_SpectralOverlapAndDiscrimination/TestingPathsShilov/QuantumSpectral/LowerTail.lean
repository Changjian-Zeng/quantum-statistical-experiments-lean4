import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Geometric control of the weighted derivative tail and the resulting rate obstruction. -/
namespace QuantumSpectral
open Finset

theorem choose_coeff {n j l : ℕ} (hl : l ≤ j) (hj : j ≤ n) :
    ((n-l).choose (j-l) : ℂ) / n.choose j = (j.choose l : ℂ) / n.choose l := by
  have hjp : (n.choose j : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  have hlp : (n.choose l : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (hl.trans hj)).ne'
  rw [div_eq_div_iff hjp hlp, mul_comm, mul_comm (j.choose l : ℂ)]
  exact_mod_cast (Nat.choose_mul hl (n := n)).symm

theorem choose_scale {c D n : ℕ} (hc : 0 < c) (hd : c * D ≤ n) (j : ℕ) :
    c^j * D.choose j ≤ n.choose j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have step : c * (D - j) ≤ n - j := by
      rw [Nat.mul_sub]
      exact (Nat.sub_le_sub_left (Nat.le_mul_of_pos_left j hc) _).trans
        (Nat.sub_le_sub_right hd j)
    apply le_of_mul_le_mul_right _ (Nat.succ_pos j)
    rw [mul_assoc, Nat.choose_succ_right_eq, Nat.choose_succ_right_eq]
    calc
      _ = (c^j * D.choose j) * (c * (D - j)) := by rw [pow_succ]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul ih step

theorem choose_tail_ratio {D n : ℕ} (hd : 0 < D) (hn : 64 * D^2 ≤ n) (j : ℕ) (hj : j ≤ D) :
    18 * (D.choose j : ℝ)^2 / (n.choose j : ℝ) ≤ 18 * (1/64 : ℝ)^j := by
  have cs : 0 < 64 * D := by positivity
  have le : 64 * D * D ≤ n := by simpa only [sq, mul_assoc] using hn
  have hjn := hj.trans ((Nat.le_mul_of_pos_left _ cs).trans le)
  have hp : (0:ℝ) < (n.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hjn
  have hc : 64^j * D.choose j ^ 2 ≤ n.choose j := by
    calc
      _ = 64^j * D.choose j * D.choose j := by rw [sq, mul_assoc]
      _ ≤ 64^j * D^j * D.choose j := Nat.mul_le_mul_right _ <|
        Nat.mul_le_mul_left _ (Nat.choose_le_pow D j)
      _ ≤ _ := by rw [← mul_pow]; exact choose_scale cs le j
  have hcr : (64 : ℝ)^j * (D.choose j : ℝ)^2 ≤ (n.choose j : ℝ) := by exact_mod_cast hc
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one, div_le_div_iff₀ hp (by positivity)]
  calc
    _ = 18 * ((64 : ℝ)^j * (D.choose j : ℝ)^2) := by ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left hcr (by norm_num)

theorem shear_rate_lower {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t)
    (h : ∃ a : ℕ → ℝ, a 0 ≤ 1/16 ∧
      (∀ j, 1 ≤ j → j ≤ 64*k →
        a j ≤ 18 * ((Nat.choose (64*k) j : ℝ)^2) / (Nat.choose (2^18*k^2) j : ℝ)) ∧
      t^(2^18*k^2) ≤ ∑ j ∈ Finset.range (64*k+1), a j) :
    1/((2:ℝ)^19*k^2) ≤ 1-t := by
  obtain ⟨a,ha,hs,hp⟩ := h
  have size : 64 * (64*k)^2 ≤ 2^18*k^2 := by ring_nf; exact le_rfl
  have geom : ∑ j ∈ range (64*k), (1/64:ℝ)^j ≤ 1/(1-1/64) := by
    rw [le_div_iff₀ (by norm_num), geom_sum_mul_neg]
    exact sub_le_self _ (by positivity)
  have small : t^(2^18*k^2) ≤ 1/2 := by
    rw [sum_range_succ'] at hp
    refine hp.trans (le_trans (add_le_add ?_ ha) (by norm_num : (18/64:ℝ) * (1/(1-1/64)) + 1/16 ≤ 1/2))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left geom (by norm_num : (0:ℝ) ≤ 18/64))
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hle : j+1 ≤ 64*k := mem_range.mp hj
    refine (hs _ (Nat.succ_pos _) hle).trans ((choose_tail_ratio (by positivity) size _ hle).trans ?_)
    rw [pow_succ]
    exact le_of_eq (by ring)
  have bern := (one_add_mul_sub_le_pow (show -1 ≤ t by linarith) _).trans small
  push_cast at bern
  rw [div_le_iff₀ (by positivity)]
  linarith

end QuantumSpectral
