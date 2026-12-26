import QuantumCommon.OrderCost
import QuantumCommon.OrderScalePell
import QuantumCommon.OrderIrrational

/-! Exact floor delivery at slope sqrt(2). For infinitely many adjacent
input lengths the minimum auxiliary dimension drops from linear order
to square-root order, even when arbitrary quantum auxiliaries are allowed. -/
noncomputable section
namespace QuantumCommon
open Real Filter QCert Matrix BlockDiagMemory
set_option maxHeartbeats 1200000

def rootTwoCost (i : ℕ) := phaseCost (√2) i ⌊√2*(i:ℝ)⌋₊

theorem root_two_attained (i : ℕ) (hi : 0 < i) :
    IsLeast (phaseDimensions (√2) i ⌊√2*(i:ℝ)⌋₊) (rootTwoCost i) := by
  have hp : (0:ℝ) < i := by exact_mod_cast hi
  have hsq : (1:ℝ) < √2 := by
    have hh := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    nlinarith [Real.sqrt_nonneg 2]
  have hm : 0 < ⌊√2*(i:ℝ)⌋₊ := hi.trans_le (Nat.le_floor
    (le_mul_of_one_le_left hp.le hsq.le))
  have hl : (⌊√2*(i:ℝ)⌋₊:ℝ) < √2*(i:ℝ) := by
    apply (Nat.floor_le (by positivity : (0:ℝ) ≤ √2*(i:ℝ))).lt_of_ne
    intro eq
    have e := (eq_div_iff hp.ne').mpr eq.symm
    exact irrational_sqrt_two.ne_rational (⌊√2*(i:ℝ)⌋₊:ℤ) (i:ℤ) (by simpa using e)
  exact (critical_dimension_law (by positivity) hm hl
    (by linarith [Nat.lt_floor_add_one (√2*(i:ℝ))])).1

theorem root_two_adjacent (N : ℕ) :
    ∃ i : ℕ, N < i ∧ 0 < i ∧
      (i:ℝ) < 15*(rootTwoCost i:ℝ) ∧ (rootTwoCost i:ℝ) ≤ 24*i ∧
      √((i+1:ℕ):ℝ) < 15*(rootTwoCost (i+1):ℝ) ∧
      (rootTwoCost (i+1):ℝ) ≤ 36*√((i+1:ℕ):ℝ) := by
  obtain ⟨i,hN,hi,⟨hm,hδ,hδ₁,hlo,hhi⟩,⟨hm',hδ',hδ₁',hlo',hhi'⟩⟩ :=
    scale_pell_adjacent N
  have hr : (0:ℝ) < √2 := by positivity
  obtain ⟨_,a,b⟩ := critical_dimension_law hr hm (sub_pos.mp hδ) hδ₁
  obtain ⟨_,c,d⟩ := critical_dimension_law hr hm' (sub_pos.mp hδ') hδ₁'
  refine ⟨i,hN,hi,hlo.trans_lt a,?_,hlo'.trans_lt c,?_⟩
  · unfold rootTwoCost
    linarith only [hhi,b]
  · unfold rootTwoCost
    linarith only [hhi',d]

theorem root_two_drop (N b : ℕ) :
    ∃ i : ℕ, N < i ∧ b * rootTwoCost (i+1) < rootTwoCost i := by
  obtain ⟨i,hi,hp,h₁,_,_,h₂⟩ := root_two_adjacent (max N ((1080*b+1)^2))
  have h : (1080*(b:ℝ)+1)^2 < (i:ℝ) := by exact_mod_cast (lt_of_le_of_lt (le_max_right _ _) hi)
  have hsq : 1080*(b:ℝ)+1 < √(i:ℝ) := (Real.lt_sqrt (by positivity : 0 ≤ 1080*(b:ℝ)+1)).mpr h
  have hstep : √((i+1:ℕ):ℝ) ≤ 2*√(i:ℝ) := by
    have hu : (1:ℝ) ≤ i := by exact_mod_cast hp
    rw [Real.sqrt_le_iff]
    push_cast
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith
  refine ⟨i,lt_of_le_of_lt (le_max_left _ _) hi,?_⟩
  have hh : 15 * ((b:ℝ) * rootTwoCost (i+1)) < 15 * (rootTwoCost i:ℝ) := by
    apply lt_trans _ h₁
    calc
      _ ≤ 1080 * (b:ℝ) * √(i:ℝ) := by
        nlinarith only [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) b),
          mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg (α:=ℝ) b)]
      _ < √(i:ℝ) * √(i:ℝ) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = _ := Real.mul_self_sqrt (by positivity)
  exact_mod_cast (lt_of_mul_lt_mul_left hh (by norm_num))

end QuantumCommon
