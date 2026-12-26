import RayCompact

namespace RayForms
open CongruentForms
set_option maxHeartbeats 800000

theorem uniform_orders {K : Type} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    (P : K → ℕ → ℝ → Prop)
    (hn : ∀ x, ∃ (U : Set K) (m : ℕ) (r : ℝ), IsOpen U ∧ x ∈ U ∧ 0 < m ∧
      0 ≤ r ∧ r < 1 ∧ ∀ y ∈ U, P y m r)
    (hm : ∀ x m (r s : ℝ), P x m r → r ≤ s → P x m s)
    (hp : ∀ x m r, P x m r → ∀ n : ℕ, 0 < n → P x (m*n) (r^n)) :
    ∃ M : ℕ, 0 < M ∧ ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧
      ∀ n : ℕ, 0 < n → ∀ x, P x (M*n) (b^n) := by
  choose U m r op inc pos nn lt loc using hn
  obtain ⟨M,hM,b,hb,bl,cover⟩ :=
    compact_orders U m r op (fun x => ⟨x,inc x⟩) pos nn lt
  refine ⟨M,hM,b,hb,bl,fun n h x => hp x M b ?_ n h⟩
  obtain ⟨i,hi,⟨k,eq⟩,rb⟩ := cover x
  have hk : 0 < k := Nat.pos_of_ne_zero (fun z => hM.ne' (by rw [eq,z,mul_zero]))
  rw [eq]
  apply hm x _ _ _ (hp x _ _ (loc i x hi) k hk)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [pow_succ]
  exact (mul_le_of_le_one_left (nn i) (pow_le_one₀ (nn i) (lt i).le)).trans rb

theorem polynomial_obstruction (M d : ℕ) {b : ℝ} (hb : 0 ≤ b) (lt : b < 1)
    (h : ∀ n : ℕ, 0 < n → (1:ℝ) ≤ (((M*n : ℕ):ℝ)+1)^d * b^n) : False := by
  apply lt.not_ge
  apply growth_limit (k := M*d) (D := 1) zero_le_one hb one_pos
  intro n hn
  have le : (((M*n : ℕ):ℝ)+1) ≤ ((n:ℝ)+1)^M := by
    rw [Nat.cast_mul,add_comm _ 1,add_comm (n:ℝ) 1]
    exact one_add_mul_le_pow (by linarith [Nat.cast_nonneg (α := ℝ) n]) M
  rw [Real.rpow_one,Real.rpow_one,one_pow,pow_mul]
  exact (h n hn).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) le d) (pow_nonneg hb n))

end RayForms
#print axioms RayForms.uniform_orders
#print axioms RayForms.polynomial_obstruction
