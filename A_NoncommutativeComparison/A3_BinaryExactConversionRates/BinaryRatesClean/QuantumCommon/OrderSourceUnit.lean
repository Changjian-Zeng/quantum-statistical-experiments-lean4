import QuantumCommon.OrderSourceUnitScalar

/-! With an always-erased row, ordinary and auxiliary-assisted block
conversion have the same matrix criterion. At a positive real rate,
eventual feasibility and feasibility strictly below have the same test. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory Real
open scoped ComplexOrder
set_option maxHeartbeats 1200000
variable {I : Type} [Fintype I] [DecidableEq I] {A B : Sq I}
    {x y r : ℝ}

private theorem unit_empty (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (i : ℕ) :
    plainBlocks (crossPair x y) (binaryRows A B) i 0 := by
  have h := plain_stable (crossPair x y) (binaryRows A B) (by
    intro j
    fin_cases j
    · exact (crossLeft_state ⟨hx.1.le,hx.2⟩).2
    · exact (crossRight_state ⟨hy.1.le,hy.2⟩).2) (by
    intro j
    fin_cases j
    · exact ha.2
    · exact hb.2)
  exact h.empty i

theorem unit_left_slope (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (i j : ℕ) (_hi : 0 < i) (hj : 0 < j) :
    plainBlocks (crossPair 1 y) (binaryRows A B) i j ↔
      (B - (exp (log y / ((j:ℝ)/i)):ℂ) • A).PosSemidef := by
  rw [cross_one_left_exp hy ha hb i hj,div_div_eq_mul_div,mul_comm (log y)]

theorem unit_left_floor_all (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hr : 0 < r)
    (h : (B - (exp (log y / r):ℂ) • A).PosSemidef) (i : ℕ) :
    plainBlocks (crossPair 1 y) (binaryRows A B) i ⌊r*i⌋₊ :=
  unit_all_floor hy ha.1 (unit_empty ⟨zero_lt_one,le_rfl⟩ hy ha hb)
    (unit_left_slope hy ha hb) h hr.le le_rfl i

theorem unit_left_rates (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hr : 0 < r) :
    let F := plainBlocks (crossPair 1 y) (binaryRows A B)
    let G := overlapBlocks (crossPair 1 y) (binaryRows A B)
    let test := (B - (exp (log y / r):ℂ) • A).PosSemidef
    (EventuallyFloor F r ↔ test) ∧ (EventuallyFloor G r ↔ test) ∧
      ((∀ a : ℝ, 0 ≤ a → a < r → EventuallyFloor F a) ↔ test) ∧
      ((∀ a : ℝ, 0 ≤ a → a < r → EventuallyFloor G a) ↔ test) := by
  intro F G test
  have he : G = F := funext fun i => funext fun j => propext
    (unit_overlap_iff ⟨zero_lt_one,le_rfl⟩ hy ha hb (Or.inl rfl) i j)
  have h := unit_slope_rates hy ha.1 hr (unit_empty ⟨zero_lt_one,le_rfl⟩ hy ha hb)
    (unit_left_slope hy ha hb)
  rw [he]
  exact ⟨h.1,h.1,h.2,h.2⟩

theorem unit_right_slope (hx : x ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (i j : ℕ) (_hi : 0 < i) (hj : 0 < j) :
    plainBlocks (crossPair x 1) (binaryRows A B) i j ↔
      (A - (exp (log x / ((j:ℝ)/i)):ℂ) • B).PosSemidef := by
  rw [cross_one_right_exp hx ha hb i hj,div_div_eq_mul_div,mul_comm (log x)]

theorem unit_right_floor_all (hx : x ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hr : 0 < r)
    (h : (A - (exp (log x / r):ℂ) • B).PosSemidef) (i : ℕ) :
    plainBlocks (crossPair x 1) (binaryRows A B) i ⌊r*i⌋₊ :=
  unit_all_floor hx hb.1 (unit_empty hx ⟨zero_lt_one,le_rfl⟩ ha hb)
    (unit_right_slope hx ha hb) h hr.le le_rfl i

theorem unit_right_rates (hx : x ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hr : 0 < r) :
    let F := plainBlocks (crossPair x 1) (binaryRows A B)
    let G := overlapBlocks (crossPair x 1) (binaryRows A B)
    let test := (A - (exp (log x / r):ℂ) • B).PosSemidef
    (EventuallyFloor F r ↔ test) ∧ (EventuallyFloor G r ↔ test) ∧
      ((∀ a : ℝ, 0 ≤ a → a < r → EventuallyFloor F a) ↔ test) ∧
      ((∀ a : ℝ, 0 ≤ a → a < r → EventuallyFloor G a) ↔ test) := by
  intro F G test
  have he : G = F := funext fun i => funext fun j => propext
    (unit_overlap_iff hx ⟨zero_lt_one,le_rfl⟩ ha hb (Or.inr rfl) i j)
  have h := unit_slope_rates hx hb.1 hr (unit_empty hx ⟨zero_lt_one,le_rfl⟩ ha hb)
    (unit_right_slope hx ha hb)
  rw [he]
  exact ⟨h.1,h.1,h.2,h.2⟩

end QuantumCommon
