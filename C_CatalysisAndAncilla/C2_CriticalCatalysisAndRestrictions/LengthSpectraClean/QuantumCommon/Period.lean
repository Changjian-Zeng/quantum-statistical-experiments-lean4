import QuantumCommon.Consecutive

/-! An additive spectrum with at least one positive length eventually contains
precisely the multiples of its least positive difference. -/
namespace QuantumCommon

theorem submonoid_period (S : AddSubmonoid ℕ) (hs : ∃ k : ℕ, 0 < k ∧ k ∈ S) :
    ∃ g N : ℕ, 0 < g ∧ (∀ n : ℕ, n ∈ S → g ∣ n) ∧
      (∀ n : ℕ, N ≤ n → g ∣ n → n ∈ S) := by
  classical
  obtain ⟨k, hk, hkS⟩ := hs
  let D : ℕ → Prop := fun d => 0 < d ∧ ∃ a ∈ S, a + d ∈ S
  have ex : ∃ d, D d := ⟨k, hk, 0, S.zero_mem, by simpa using hkS⟩
  let g := Nat.find ex
  obtain ⟨hg, a, ha, hag⟩ : D g := Nat.find_spec ex
  have mul_mem (x : ℕ) (hx : x ∈ S) (q : ℕ) : q*x ∈ S := by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul]; exact S.add_mem ih hx
  have div (n : ℕ) (hn : n ∈ S) : g ∣ n := by
    apply Nat.dvd_of_mod_eq_zero
    by_contra hz
    have hdiff : D (n%g) := by
      refine ⟨Nat.pos_of_ne_zero hz, n/g*(a+g), mul_mem _ hag _, ?_⟩
      rw [Nat.mul_add, Nat.add_assoc, Nat.mul_comm (n/g) g, Nat.div_add_mod]
      exact S.add_mem (mul_mem _ ha _) hn
    exact (Nat.mod_lt n hg).not_ge (Nat.find_min' ex hdiff)
  -- Translate by a known positive member in case the minimizing pair starts at zero.
  obtain ⟨b, hb⟩ := div (k+a) (S.add_mem hkS ha)
  have hbpos : 1 ≤ b := by
    by_contra! h
    rw [show b = 0 by omega, Nat.mul_zero] at hb
    omega
  have left : g*b ∈ S := by rw [← hb]; exact S.add_mem hkS ha
  have right : g*(b+1) ∈ S := by
    rw [Nat.mul_succ, ← hb, Nat.add_assoc]
    exact S.add_mem hkS hag
  have hit := consecutive_fill (S := fun i => g*i ∈ S)
    (by simp) (fun i j hi hj => by rw [Nat.mul_add]; exact S.add_mem hi hj)
    b hbpos left right
  refine ⟨g, g*(b*(b-1)), hg, div, ?_⟩
  rintro _ hn ⟨m, rfl⟩
  exact hit m (Nat.le_of_mul_le_mul_left hn hg)

end QuantumCommon
