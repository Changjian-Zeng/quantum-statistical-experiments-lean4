import QuantumCommon.EdgeOpenScalar

/-! Strict tests suffice for all rates below a given threshold. The
conclusion makes no claim that the endpoint itself can be attained.
The family of tests may be infinite or empty. -/
namespace QuantumCommon

theorem open_rate_iff {ι : Type} {p q : ι → ℝ} {F G : ℕ → ℕ → Prop}
    (hp : ∀ i, p i ∈ Set.Ioo (0:ℝ) 1) (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1)
    (hs : BlockStable F) (hfg : ∀ n m, F n m → G n m)
    (hn : ∀ n m, G n m → ∀ i, p i ^ n ≤ q i ^ m)
    (hl : ∀ n m : ℕ, 0 < n → 0 < m → (∀ i, p i ^ n < q i ^ m) →
      ∃ k : ℕ, 0 < k ∧ F (k*n) (k*m)) (r : ℝ) (hr : 0 ≤ r) :
    ((∀ i, p i ≤ q i ^ r) ↔ (∀ a : ℝ, 0 ≤ a → a < r → EventuallyFloor F a)) ∧
    ((∀ i, p i ≤ q i ^ r) ↔ (∀ a : ℝ, 0 ≤ a → a < r → EventuallyFloor G a)) := by
  have forward (h : ∀ i, p i ≤ q i ^ r) (a : ℝ) (ha : 0 ≤ a) (har : a < r) :
      EventuallyFloor F a := by
    obtain ⟨n,m,hn',hm,ha',hr'⟩ := edge_between ha har
    obtain ⟨k,hk,hF⟩ := hl n m hn' hm
      (fun i => edge_strict_power (hp i) (hq i) (ha.trans_lt har) (h i) hn' hr')
    have hkn := Nat.mul_pos hk hn'
    apply eventual_of_better_block hs hkn hF ha
    apply (lt_div_iff₀ (by exact_mod_cast hkn : (0:ℝ) < (↑(k*n:ℕ):ℝ))).mpr
    rw [Nat.cast_mul,Nat.cast_mul,mul_left_comm]
    exact mul_lt_mul_of_pos_left ha' (by exact_mod_cast hk)
  have lift (a : ℝ) (h : EventuallyFloor F a) : EventuallyFloor G a := by
    obtain ⟨N,hN⟩ := h
    exact ⟨N,fun n hn' => hfg _ _ (hN n hn')⟩
  have reverse (h : ∀ a : ℝ, 0 ≤ a → a < r → EventuallyFloor G a) (i : ι) :
      p i ≤ q i ^ r := by
    by_contra! hbad
    obtain ⟨b,hb,hbr,hbound⟩ := edge_rate_obstruction (hp i) (hq i) hr hbad
    obtain ⟨a,hba,har⟩ := exists_between hbr
    have hu : b ∈ upperBounds (blockSlopes G) := by
      rintro _ ⟨n,m,hn',hG,rfl⟩
      exact (div_le_iff₀ (by exact_mod_cast hn' : (0:ℝ) < n)).mpr
        (hbound n m (hn n m hG i))
    exact hba.not_ge (eventual_le_block_bound hu (h a (hb.trans hba.le) har))
  exact ⟨⟨forward,fun h => reverse (fun a ha har => lift a (h a ha har))⟩,
    ⟨fun h a ha har => lift a (forward h a ha har),reverse⟩⟩

end QuantumCommon
