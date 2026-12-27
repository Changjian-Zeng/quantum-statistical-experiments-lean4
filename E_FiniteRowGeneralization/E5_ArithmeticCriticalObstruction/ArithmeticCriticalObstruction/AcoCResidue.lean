import AcoCBase

namespace ArithmeticCriticalObstruction
open Finset

variable {n p q l : ℕ}

theorem feasible_div (_hq : 0 < q) (hn : 0 < n) (h : feasible p q n) : 1 ≤ n/q := by
  have h' := h n le_rfl
  by_contra! hz
  rw [Nat.lt_one_iff.mp hz,mul_zero] at h'
  omega

theorem feasible_lower (hq : 0 < q) (hn : 0 < n) (h : feasible p q n) :
    2*q-2 ≤ n := by
  have hd := (Nat.le_div_iff_mul_le hq).mp (feasible_div hq hn h)
  have hl := h (q-1) (by omega)
  rw [Nat.div_eq_of_lt (by omega : q-1 < q),mul_zero] at hl
  omega

theorem residue_of_feasible (hq : 0 < q) (hn : 0 < n) (h : feasible p q n) :
    residue p q n := by
  let j := n/q
  let r := n%q
  have hj : 1 ≤ j := feasible_div hq hn h
  have he : j*q+r = n := by unfold j r; rw [mul_comm,Nat.div_add_mod]
  have hm : (j-1)*q+q = j*q := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hj]
  have hi : (j*q-1)/q = j-1 := Nat.div_eq_of_lt_le (by omega)
    (by rw [Nat.sub_add_cancel hj]; omega)
  have hk := h (j*q-1) (by omega)
  rw [hi,mul_comm (p+q),mul_add] at hk
  have hl : 2*n ≤ n + (p+q)*j := h n le_rfl
  rw [mul_comm (p+q),mul_add] at hl
  change 1 ≤ j ∧ q ≤ (j-1)*p + 2 + r ∧ r ≤ j*p
  omega

theorem feasible_of_residue (hq : 0 < q) (hp : p ≤ q) (h : residue p q n) :
    feasible p q n := by
  intro k hk
  let i := k/q
  let j := n/q
  let r := n%q
  have he : j*q+r = n := by unfold j r; rw [mul_comm,Nat.div_add_mod]
  have hl : i*q+k%q = k := by unfold i; rw [mul_comm,Nat.div_add_mod]
  have hm := Nat.mod_lt k hq
  have hi : i ≤ j := Nat.div_le_div_right hk
  obtain ⟨hj,hx,hy⟩ := h
  change 1 ≤ j at hj
  change q ≤ (j-1)*p + 2 + r at hx
  change r ≤ j*p at hy
  change 2*k ≤ n + (p+q)*i
  rw [mul_comm (p+q),mul_add]
  rcases hi.eq_or_lt with h'|h'
  · rw [h']
    omega
  have hu : i*(q-p) ≤ (j-1)*(q-p) := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.mul_sub,Nat.mul_sub] at hu
  have he' : (j-1)*q+q = j*q := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hj]
  have h1 := Nat.mul_le_mul_left i hp
  have h2 := Nat.mul_le_mul_left (j-1) hp
  omega

theorem feasible_iff_residue (hq : 0 < q) (hp : p ≤ q) (hn : 0 < n) :
    feasible p q n ↔ residue p q n :=
  ⟨residue_of_feasible hq hn,feasible_of_residue hq hp⟩

theorem feasible_large (hq : 0 < q) (hp : p ≤ q) (hlo : q ≤ 3*p) (hn : 4*q ≤ n) :
    feasible p q n := by
  have hj : 4 ≤ n/q := (Nat.le_div_iff_mul_le hq).mpr hn
  have hx : q ≤ (n/q-1)*p := hlo.trans (Nat.mul_le_mul_right _ (by omega))
  have hy : q ≤ (n/q)*p := hlo.trans (Nat.mul_le_mul_right _ (by omega))
  exact feasible_of_residue hq hp ⟨by omega,by omega,(Nat.mod_lt n hq).le.trans hy⟩

end ArithmeticCriticalObstruction
