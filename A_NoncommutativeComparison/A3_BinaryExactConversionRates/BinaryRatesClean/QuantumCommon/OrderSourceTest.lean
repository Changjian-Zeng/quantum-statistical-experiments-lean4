import QuantumCommon.OrderSourceTestBase

/-! Necessity for arbitrary operational relations. Only tests for
positive input and positive output lengths are required. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory Real
open scoped ComplexOrder
set_option maxHeartbeats 1200000
variable {I : Type} [Fintype I] [DecidableEq I] {A B : Sq I}
    {x y t r : ℝ} {F : ℕ → ℕ → Prop}

private theorem test_edge_le_one (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) : edgeSeg x y s ≤ 1 := by
  rw [edgeSeg,ite_eq_left ⟨hx.1,hy.1⟩]
  rcases le_total y x with h | h
  · exact (mul_le_of_le_one_right hx.1.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hs.1 (Real.log_nonpos (div_pos hy.1 hx.1).le
        ((div_le_one hx.1).mpr h))))).trans hx.2
  · have hlog := Real.log_nonneg ((one_le_div hx.1).mpr h)
    have he := Real.exp_le_exp.mpr (mul_le_of_le_one_left hlog hs.2)
    rw [Real.exp_log (div_pos hy.1 hx.1)] at he
    have ht := mul_le_mul_of_nonneg_left he hx.1.le
    rw [mul_div_cancel₀ _ hx.1.ne'] at ht
    exact ht.trans hy.2

/-- A violated scalar inequality separates even the supremum of the
eventual rates from the proposed slope. The case p = 1 is included. -/
theorem real_test_obstruction {p q : ℝ} (hp : p ≤ 1) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hr : 0 ≤ r) (hbad : q^r < p)
    (hf : ∀ i j : ℕ, 0 < i → 0 < j → F i j → p^i ≤ q^j) :
    ∃ b : ℝ, 0 ≤ b ∧ b < r ∧ b ∈ upperBounds (blockSlopes F) := by
  obtain ⟨a,h₁,h₂⟩ := exists_between hbad
  have ha : a ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨(Real.rpow_nonneg hq.1 r).trans_lt h₁,h₂.trans_le hp⟩
  obtain ⟨b,hb,hbr,hbound⟩ := edge_rate_obstruction ha hq hr h₁
  refine ⟨b,hb,hbr,?_⟩
  rintro _ ⟨i,j,hi,hF,rfl⟩
  rcases Nat.eq_zero_or_pos j with hj|hj
  · simpa [hj] using hb
  apply (div_le_iff₀ (by exact_mod_cast hi : (0:ℝ) < i)).mpr
  exact hbound i j ((pow_le_pow_left₀ ha.1.le h₂.le i).trans (hf i j hi hj hF))

theorem real_order_obstruction (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hr : 0 < r)
    (he : log (x/y) = r*t)
    (hf : ∀ i j : ℕ, 0 < i → 0 < j → F i j →
      ∀ s ∈ Set.Icc (0:ℝ) 1, edgeSeg x y s ^ i ≤ commonProfile A B s ^ j)
    (hbad : commonRoot A (tiltRow B t)^r < x) :
    ∃ b : ℝ, 0 ≤ b ∧ b < r ∧ b ∈ upperBounds (blockSlopes F) := by
  have h := mt (real_test_le hx hy ha hb hr he).mpr hbad.not_ge
  push Not at h
  obtain ⟨s,hs,hs'⟩ := h
  exact real_test_obstruction (test_edge_le_one hx hy hs)
    ⟨profile_nn ha.1 hb.1 _ hs,profile_le_one ha hb hs⟩ hr.le hs'
    (fun i j hi hj hF => hf i j hi hj hF s hs)

theorem real_floor_necessary (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hr : 0 < r)
    (he : log (x/y) = r*t)
    (hf : ∀ i j : ℕ, 0 < i → 0 < j → F i j →
      ∀ s ∈ Set.Icc (0:ℝ) 1, edgeSeg x y s ^ i ≤ commonProfile A B s ^ j)
    (h : EventuallyFloor F r) : x ≤ commonRoot A (tiltRow B t)^r := by
  by_contra! hbad
  obtain ⟨_,_,hbr,hu⟩ := real_order_obstruction hx hy ha hb hr he hf hbad
  exact hbr.not_ge (eventual_le_block_bound hu h)

theorem real_open_necessary (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hr : 0 < r)
    (he : log (x/y) = r*t)
    (hf : ∀ i j : ℕ, 0 < i → 0 < j → F i j →
      ∀ s ∈ Set.Icc (0:ℝ) 1, edgeSeg x y s ^ i ≤ commonProfile A B s ^ j)
    (h : ∀ a : ℝ, 0 ≤ a → a < r → EventuallyFloor F a) :
    x ≤ commonRoot A (tiltRow B t)^r := by
  by_contra! hbad
  obtain ⟨_,hb,hbr,hu⟩ := real_order_obstruction hx hy ha hb hr he hf hbad
  obtain ⟨a,hba,har⟩ := exists_between hbr
  exact hba.not_ge (eventual_le_block_bound hu (h a (hb.trans hba.le) har))

end QuantumCommon
