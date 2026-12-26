import Mathlib.NumberTheory.DiophantineApproximation.Basic
import QuantumCommon.OrderCost

/-! The drop between consecutive block lengths occurs at every positive
irrational slope. First obtain a return to a right neighbourhood of zero
using an integer multiple of a two-sided Dirichlet approximation. -/
noncomputable section
namespace QuantumCommon
open Real
set_option maxHeartbeats 1200000

theorem small_floor_gap {r ε : ℝ} (hr : 0 < r) (hir : Irrational r)
    (he : 0 < ε) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ 0 < r*n - ⌊r*n⌋₊ ∧ r*n - ⌊r*n⌋₊ < ε := by
  have finish (n : ℕ) (hn : N < n) (z : ℤ) (hz : (z:ℝ) ≤ r*n)
      (ht : r*n-z < ε) : 0 < r*n - ⌊r*n⌋₊ ∧ r*n - ⌊r*n⌋₊ < ε := by
    have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn
    have hz' : z ≤ (⌊r*n⌋₊:ℤ) := by
      by_cases ht : 0 ≤ z
      · have hzz : (z.toNat:ℝ) ≤ r*n := by
          rw [← Int.cast_natCast,Int.toNat_of_nonneg ht]
          exact hz
        have := Nat.le_floor hzz
        omega
      · omega
    have hlt : (⌊r*n⌋₊:ℝ) < r*n := by
      apply (Nat.floor_le (by positivity : 0 ≤ r*n)).lt_of_ne
      intro eq
      have e := (eq_div_iff hp.ne').mpr eq.symm
      exact hir.ne_rational (⌊r*n⌋₊:ℤ) (n:ℤ) (by simpa using e)
    have hz'' : (z:ℝ) ≤ ⌊r*n⌋₊ := by exact_mod_cast hz'
    exact ⟨sub_pos.mpr hlt,lt_of_le_of_lt (sub_le_sub_left hz'' _) ht⟩
  let a := min ε 1
  have ha : 0 < a := lt_min he zero_lt_one
  obtain ⟨M,hM⟩ := exists_nat_gt (1/a)
  have hp : 0 < M := Nat.cast_pos.mp (lt_trans (by positivity) hM)
  obtain ⟨k,hk,_,hd⟩ := exists_nat_abs_mul_sub_round_le (r*(N+1:ℕ)) hp
  let i := k*(N+1)
  have hi : N < i := lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left _ hk)
  let j := round ((k:ℝ)*(r*(N+1:ℕ)))
  have hd' : |r*i - j| < a := by
    rw [show r*i = (k:ℝ)*(r*(N+1:ℕ)) by unfold i; push_cast; ring]
    refine hd.trans_lt ((div_lt_iff₀ (by positivity)).mpr ?_)
    linarith [(div_lt_iff₀ ha).mp hM]
  rcases le_or_gt (j:ℝ) (r*i) with h|h
  · exact ⟨i,hi,finish i hi j h ((le_abs_self _).trans_lt (hd'.trans_le (min_le_left _ _)))⟩
  let d := (j:ℝ)-r*i
  have hd₀ : 0 < d := sub_pos.mpr h
  have hd₁ : d < a := by rw [abs_sub_comm,abs_of_pos hd₀] at hd'; exact hd'
  let l := ⌊1/d⌋₊
  have hl : 0 < l := Nat.le_floor ((le_div_iff₀ hd₀).mpr
    (by norm_num; exact (hd₁.trans_le (min_le_right _ _)).le))
  have hlo := (le_div_iff₀ hd₀).mp (Nat.floor_le (by positivity : 0 ≤ 1/d))
  have hhi := (div_lt_iff₀ hd₀).mp (Nat.lt_floor_add_one (1/d))
  change (l:ℝ)*d ≤ 1 at hlo
  change 1 < ((l:ℝ)+1)*d at hhi
  have hn : N < l*i := hi.trans_le (Nat.le_mul_of_pos_left _ hl)
  have eq : r*(l*i:ℕ)-((l*j-1:ℤ):ℝ) = 1 - l*d := by unfold d; push_cast; ring
  exact ⟨l*i,hn,finish _ hn (l*j-1) (by linarith) (by linarith [hd₁.trans_le (min_le_left ε 1)])⟩


theorem adjacent_gap_drop {r : ℝ} {n m m' b : ℕ} (hr : 0 < r)
    (hm : 0 < m) (hm' : 0 < m') (hc : (m':ℝ) ≤ 4*m)
    (ha : 0 < r*n - m) (hu : r*n - m ≤ 1)
    (ha' : 0 < r*(n+1:ℕ) - m') (hu' : r*(n+1:ℕ) - m' ≤ 1)
    (hd : 4*(180*(b:ℝ))^2*(r*n - m) < r*(n+1:ℕ) - m') :
    b * phaseCost r (n+1) m' < phaseCost r n m := by
  obtain ⟨_,lo,_⟩ := critical_dimension_law hr hm (sub_pos.mp ha) hu
  obtain ⟨_,_,up⟩ := critical_dimension_law hr hm' (sub_pos.mp ha') hu'
  let x := r*n - m
  let y := r*(n+1:ℕ) - m'
  let c := 180*(b:ℝ)
  have cmp : c^2 * ((m':ℝ)/y) < (m:ℝ)/x := by
    rw [← mul_div_assoc, div_lt_div_iff₀ ha' ha]
    calc
      _ = (c^2*x)*m' := by ring
      _ ≤ (c^2*x)*(4*m) := mul_le_mul_of_nonneg_left hc (mul_nonneg (sq_nonneg _) ha.le)
      _ = (m:ℝ)*(4*c^2*x) := by ring
      _ < _ := mul_lt_mul_of_pos_left hd (by positivity : 0 < (m:ℝ))
  have bound : c * √((m':ℝ)/y) < √((m:ℝ)/x) := by
    apply (Real.lt_sqrt (by unfold c; positivity)).mpr
    rw [mul_pow,Real.sq_sqrt (div_nonneg (by positivity) ha'.le)]
    exact cmp
  have hh : 15*((b:ℝ)*phaseCost r (n+1) m') < 15*phaseCost r n m := by
    calc
      _ = (15*(b:ℝ))*phaseCost r (n+1) m' := by ring
      _ ≤ (15*(b:ℝ))*(12*√((m':ℝ)/y)) := mul_le_mul_of_nonneg_left up (by positivity)
      _ = c*√((m':ℝ)/y) := by unfold c; ring
      _ < _ := bound.trans lo
  exact_mod_cast (lt_of_mul_lt_mul_left hh (by norm_num))

theorem irrational_adjacent_drop {r : ℝ} (hr : 0 < r) (hir : Irrational r) (N b : ℕ) :
    ∃ n : ℕ, N < n ∧ 0 < ⌊r*n⌋₊ ∧
      b * phaseCost r (n+1) ⌊r*(n+1:ℕ)⌋₊ < phaseCost r n ⌊r*n⌋₊ := by
  let f := r - ⌊r⌋₊
  have hf : 0 < f := by
    apply sub_pos.mpr
    apply (Nat.floor_le hr.le).lt_of_ne
    intro h
    exact hir.ne_rational (⌊r⌋₊:ℤ) 1 (by simpa using h.symm)
  have hlt : f < 1 := by unfold f; linarith [Nat.lt_floor_add_one r]
  let C := 4*(180*(b:ℝ))^2
  have hc : 0 ≤ C := by unfold C; positivity
  obtain ⟨M,hM⟩ := exists_nat_gt (1/r)
  obtain ⟨n,hn,hp,he⟩ := small_floor_gap hr hir
    (lt_min (sub_pos.mpr hlt) (div_pos hf (by positivity : 0 < C+1))) (max N M)
  have hn' : 1 < r*n := by
    have hh : 1/r < (n:ℝ) := hM.trans (by exact_mod_cast (max_lt_iff.mp hn).2)
    linarith [(div_lt_iff₀ hr).mp hh]
  have hm : 0 < ⌊r*n⌋₊ := Nat.le_floor (by simpa using hn'.le)
  have hnr : r ≤ r*n := le_mul_of_one_le_right hr.le
    (by exact_mod_cast Nat.zero_lt_of_lt hn)
  have hnxt : 1 < r*(n+1:ℕ) := by push_cast; linarith
  have hm' : 0 < ⌊r*(n+1:ℕ)⌋₊ := Nat.le_floor (by simpa using hnxt.le)
  have hcompare : (⌊r*(n+1:ℕ)⌋₊:ℝ) ≤ 4*⌊r*n⌋₊ := by
    have q := Nat.floor_le (le_trans zero_le_one hnxt.le)
    push_cast at q ⊢
    linarith [Nat.lt_floor_add_one (r*n),show (1:ℝ) ≤ ⌊r*n⌋₊ by exact_mod_cast hm]
  obtain ⟨hs,hd⟩ := lt_min_iff.mp he
  have hupper : (⌊r*(n+1:ℕ)⌋₊:ℝ) ≤ (⌊r*n⌋₊:ℝ) + ⌊r⌋₊ := by
    have q := Nat.floor_le (le_trans zero_le_one hnxt.le)
    push_cast at q
    unfold f at hs
    have heq : ⌊r*(n+1:ℕ)⌋₊ < ⌊r*n⌋₊ + ⌊r⌋₊ + 1 := by
      apply Nat.cast_lt (α := ℝ) |>.mp
      push_cast
      linarith
    exact_mod_cast Nat.le_of_lt_succ heq
  have hl : f < r*(n+1:ℕ) - ⌊r*(n+1:ℕ)⌋₊ := by
    unfold f
    have heq : r*(n+1:ℕ) = r*n+r := by push_cast; ring
    linarith only [heq,hupper,hp]
  refine ⟨n,(max_lt_iff.mp hn).1,hm,adjacent_gap_drop hr hm hm' hcompare hp
    (by linarith) (hf.trans hl) (by linarith [Nat.lt_floor_add_one (r*(n+1:ℕ))]) ?_⟩
  change C*(r*n-⌊r*n⌋₊) < _
  linarith [(lt_div_iff₀ (by positivity : 0 < C+1)).mp hd]

end QuantumCommon
