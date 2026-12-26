import QuantumCommon.ProductTight

/-! A fixed register at a divisor request. A proper refinement of its
period must at least double the period-index lower bound. -/
namespace QuantumCommon
open QuantumCat
variable {S : AddSubmonoid ℕ} {g h d c N : ℕ} {X Y : Experiment 2 d}

/-- The same register must work at h. No replacement by length-dependent
witnesses is permitted. Only the ambient period, not its onset, is used. -/
theorem Realizes.small_register_rigid (r : Realizes S X Y) (p : LengthPeriod S g N)
    (hd : h ∣ g) {K : Experiment 2 c} (hk : PairwiseAux K)
    (small : c < 2 * (g / h)) (hit : fixedBlocks X Y K h h) :
    ∀ n : ℕ, fixedBlocks X Y K n n ↔ h ∣ n := by
  obtain ⟨l, M, q, hl, cost⟩ := r.period_lower p hk
  have hh := Nat.pos_of_dvd_of_pos hd p.pos
  have sub : l ∣ h := q.divides h hit
  have eq : l = h := by
    by_contra ne
    have twice : 2 * l ≤ h := by
      obtain ⟨k, he⟩ := sub
      have hk : 2 ≤ k := by
        by_contra! hlt
        rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
        · rw [Nat.mul_zero] at he
          exact hh.ne' he
        · rw [Nat.mul_one] at he
          exact ne he.symm
      rw [he, Nat.mul_comm l]
      exact Nat.mul_le_mul_right l hk
    have bound : 2 * (g / h) ≤ g / l := by
      apply Nat.le_of_mul_le_mul_right _ q.pos
      rw [Nat.div_mul_cancel hl, Nat.mul_comm 2 (g / h), Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ twice).trans (Nat.div_mul_cancel hd).le
    exact small.not_ge (bound.trans cost)
  subst l
  refine fun n => ⟨q.divides n, ?_⟩
  rintro ⟨t, rfl⟩
  have stable := fixed_stable X Y K (fun i => (r.hx i).2) (fun i => (r.hy i).2)
  exact repeat_block stable hit t

/-- In a pure progression, a single commuting faithful witness at h realizes
the exact progression starting at zero. The lower bound allows arbitrary
pairwise auxiliaries, including singular ones. -/
theorem Realizes.pure_table (r : Realizes S X Y) (p : LengthPeriod S g 0) (hd : h ∣ g) :
    (∃ K : Experiment 2 (g/h), FaithfulAux K ∧ K 0 * K 1 = K 1 * K 0 ∧
      ∀ n : ℕ, fixedBlocks X Y K n n ↔ h ∣ n) ∧
    ∀ c (K : Experiment 2 c), PairwiseAux K →
      (∀ n : ℕ, fixedBlocks X Y K n n ↔ h ∣ n) → g/h ≤ c := by
  have hh := Nat.pos_of_dvd_of_pos hd p.pos
  have eq : minCatDim S h = g/h := by
    rw [p.cost h (Nat.zero_le _), Nat.gcd_eq_right hd]
  have cost : RequestCost X Y h (g/h) := eq ▸ r.request_cost h hh
  obtain ⟨⟨K, hk, hc, hit⟩, lower⟩ := cost
  have pos := hk.1
  exact ⟨⟨K, hk, hc, r.small_register_rigid p hd (faithful_aux_pairwise hk) (by omega) hit⟩,
    fun _ L hl tab => lower _ L hl ((tab h).mpr (dvd_refl h))⟩

/-- The optimal upper bound for an exact table, including negative entries. -/
theorem Realizes.pure_table_bound (r : Realizes S X Y) (p : LengthPeriod S g 0)
    (hd : h ∣ g) (b : ℕ) :
    ((∃ c ≤ b, ∃ K : Experiment 2 c, PairwiseAux K ∧
      ∀ n : ℕ, fixedBlocks X Y K n n ↔ h ∣ n) ↔ g/h ≤ b) ∧
    ((∃ c ≤ b, ∃ K : Experiment 2 c, FaithfulAux K ∧ K 0 * K 1 = K 1 * K 0 ∧
      ∀ n : ℕ, fixedBlocks X Y K n n ↔ h ∣ n) ↔ g/h ≤ b) := by
  obtain ⟨⟨K, hk, hc, f⟩, lower⟩ := r.pure_table p hd
  exact ⟨⟨fun ⟨c, hb, L, hl, t⟩ => (lower c L hl t).trans hb,
      fun hle => ⟨_, hle, K, faithful_aux_pairwise hk, f⟩⟩,
    ⟨fun ⟨c, hb, L, hl, _, t⟩ => (lower c L (faithful_aux_pairwise hl) t).trans hb,
      fun hle => ⟨_, hle, K, hk, hc, f⟩⟩⟩

end QuantumCommon
