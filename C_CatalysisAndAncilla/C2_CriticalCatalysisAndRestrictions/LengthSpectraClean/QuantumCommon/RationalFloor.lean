import QuantumCommon.BlockRate

/-! A single attainable block with integral target gives exact translation
of rounded outputs by that period. One index can therefore cover all the
feasible rounded lengths, even when the feasible lengths have gaps. -/
namespace QuantumCommon

variable {ι : Type} (F : ι → ℕ → ℕ → Prop)
  (st : ∀ i, BlockStable (F i))
  (hd : ∀ i j, ∃ k, ∀ n m, F i n m ∨ F j n m → F k n m)

private theorem floor_shift {r : ℝ} (hr : 0 ≤ r) {l b : ℕ}
    (hb : r * l = b) (n : ℕ) :
    ⌊r * ((n + l : ℕ) : ℝ)⌋₊ = ⌊r * n⌋₊ + b := by
  rw [Nat.cast_add, mul_add, hb]
  have h : 0 ≤ r * (n : ℝ) := mul_nonneg hr (Nat.cast_nonneg n)
  exact Nat.floor_add_natCast h _

include st hd in
/-- The selected index is independent of the input length. No eventual
attainability is assumed, only one positive integral period. -/
theorem period_floor_max {r : ℝ} (hr : 0 ≤ r) {l b : ℕ} (hl : 0 < l)
    (hb : r * l = b) (hit : ∃ i, F i l b) :
    ∃ k, ∀ n : ℕ, (∃ i, F i n ⌊r * n⌋₊) ↔ F k n ⌊r * n⌋₊ := by
  classical
  obtain ⟨i, hi⟩ := hit
  have fill (k : ι) (hk : F k l b) {m n : ℕ}
      (hm : F k m ⌊r * m⌋₊) (hle : m ≤ n) (heq : m % l = n % l) :
      F k n ⌊r * n⌋₊ := by
    have hall (t : ℕ) : F k (m + l*t) ⌊r * ((m + l*t : ℕ) : ℝ)⌋₊ := by
      induction t with
      | zero => simpa using hm
      | succ t ih =>
        rw [Nat.mul_succ, ← Nat.add_assoc, floor_shift hr hb]
        exact (st k).add ih hk
    have he : n = m + l * (n / l - m / l) := by
      rw [Nat.mul_sub]
      have h₁ := Nat.mod_add_div m l
      have h₂ := Nat.mod_add_div n l
      omega
    exact he.symm ▸ hall (n / l - m / l)
  have combine (s : Finset ℕ) :
      ∃ k, F k l b ∧ ∀ n : ℕ, n % l ∈ s → (∃ j, F j n ⌊r * n⌋₊) → F k n ⌊r * n⌋₊ := by
    induction s using Finset.induction_on with
    | empty => exact ⟨i, hi, fun n h => by simp at h⟩
    | @insert t s _ ih =>
      obtain ⟨k, hk, hs⟩ := ih
      by_cases e : ∃ m : ℕ, m % l = t ∧ ∃ j, F j m ⌊r * m⌋₊
      · obtain ⟨hm, j, hj⟩ := Nat.find_spec e
        obtain ⟨u, hu⟩ := hd k j
        have hp := hu l b (.inl hk)
        refine ⟨u, hp, fun n hn hx => ?_⟩
        rcases Finset.mem_insert.mp hn with he | he
        · exact fill u hp (hu _ _ (.inr hj)) (Nat.find_min' e ⟨he, hx⟩) (hm.trans he.symm)
        · exact hu _ _ (.inl (hs n he hx))
      · refine ⟨k, hk, fun n hn hx => ?_⟩
        rcases Finset.mem_insert.mp hn with he | he
        · exact (e ⟨n, he, hx⟩).elim
        · exact hs n he hx
  obtain ⟨k, _, hk⟩ := combine (Finset.range l)
  exact ⟨k, fun n => ⟨hk n (Finset.mem_range.mpr (Nat.mod_lt n hl)), fun h => ⟨k, h⟩⟩⟩

include st hd in
/-- At any nonnegative rational target, one index suffices on the entire
eventual tail whenever a length-dependent index suffices. -/
theorem rational_floor (p q : ℕ) (hq : 0 < q) :
    EventuallyFloor (fun n m => ∃ i, F i n m) ((p:ℝ)/q) ↔
      ∃ i, EventuallyFloor (F i) ((p:ℝ)/q) := by
  constructor
  · rintro ⟨N, hN⟩
    have hn : N ≤ q * (N+1) := le_trans (Nat.le_succ N) (Nat.le_mul_of_pos_left _ hq)
    have he : (p:ℝ)/q * ((q * (N+1) : ℕ) : ℝ) = ((p * (N+1) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul, ← mul_assoc, div_mul_cancel₀ _ (by positivity : (q:ℝ) ≠ 0)]
    have hit := hN _ hn
    dsimp only at hit
    rw [he, Nat.floor_natCast] at hit
    obtain ⟨k, hk⟩ := period_floor_max F st hd (by positivity)
      (Nat.mul_pos hq (Nat.succ_pos N)) he hit
    exact ⟨k, N, fun n h => (hk n).mp (hN n h)⟩
  · rintro ⟨k, N, hN⟩
    exact ⟨N, fun n h => ⟨k, hN n h⟩⟩

end QuantumCommon

