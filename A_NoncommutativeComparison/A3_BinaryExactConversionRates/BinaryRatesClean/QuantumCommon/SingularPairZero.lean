import QuantumCommon.CrossCodec

/-! Closed erasure parameters, including zero lengths. If one common
symbol vanishes in the input block, the two rows can be perfectly read
and any target prepared. Both empty powers are interpreted as one. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 2200000
variable {x y p q : ℝ} {n m : ℕ}

private def erasureRows (x y : ℝ) : Fin 2 → Fin 3 → ℝ := ![![1-x,x,0],![0,y,1-y]]

private theorem erasureRows_eq (x y : ℝ) :
    ternary x y = fun i => diagonal (fun j => (erasureRows x y i j : ℂ)) := by
  funext i
  fin_cases i <;> change diagonal _ = diagonal _ <;> congr 1 <;> funext j <;>
    fin_cases j <;> simp [erasureRows]

theorem ternary_read (hz : x = 0 ∨ y = 0) : Exact (ternary x y) (ternary 0 0) := by
  obtain ⟨r,hr,hr',hrx,hry⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ r*x = x ∧ r*y = 0 := by
    rcases hz with h | h
    · exact ⟨0,le_rfl,zero_le_one,by simp [h],zero_mul _⟩
    · exact ⟨1,zero_le_one,le_rfl,one_mul _,by simp [h]⟩
  let K : Fin 3 → Fin 3 → ℝ := ![![1,r,0],![0,0,0],![0,1-r,1]]
  have hn : ∀ j i, 0 ≤ K j i := by
    intro j i
    fin_cases j <;> fin_cases i <;> simp [K,hr,hr']
  have hsum : ∀ i, ∑ j, K j i = 1 := by
    intro i
    fin_cases i <;> simp [K,Fin.sum_univ_succ]
  have hrow (i : Fin 2) (j : Fin 3) : ∑ k, K j k * erasureRows x y i k = erasureRows 0 0 i j := by
    fin_cases i <;> fin_cases j <;> simp [erasureRows,K,Fin.sum_univ_succ,sub_mul,hrx,hry]
  obtain ⟨Φ,hΦ⟩ := QuantumErasure.stochastic_channel K hn hsum
  rw [erasureRows_eq, erasureRows_eq]
  refine ⟨Φ, fun i => ?_⟩
  simp only [hΦ, hrow]

theorem cross_build_zero (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hz : x^n = 0 ∨ y^n = 0) :
    plainBlocks (crossPair x y) (crossPair p q) n m := by
  have h0 : (0:ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have h₁ : p^m ∈ Set.Icc (0:ℝ) 1 := ⟨pow_nonneg hp.1 m,pow_le_one₀ hp.1 hp.2⟩
  have h₂ : q^m ∈ Set.Icc (0:ℝ) 1 := ⟨pow_nonneg hq.1 m,pow_le_one₀ hq.1 hq.2⟩
  exact exact_trans (cross_codec hx hy n).1
    (exact_trans (ternary_read hz)
      (exact_trans (ternary_mono h0 h0 h₁ h₂ h₁.1 h₂.1) (cross_codec hp hq m).2))

private theorem cross_endpoint_le (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hq : q ∈ Set.Icc (0:ℝ) 1) :
    commonProfile (crossLeft p) (crossRight q) 0 ≤ p ∧
    commonProfile (crossLeft p) (crossRight q) 1 ≤ q := by
  by_cases h : 0 < p ∧ 0 < q
  · obtain ⟨e,f⟩ := cross_endpoint (show p ∈ Set.Ioc (0:ℝ) 1 from ⟨h.1,hp.2⟩)
      (show q ∈ Set.Ioc (0:ℝ) 1 from ⟨h.2,hq.2⟩)
    exact ⟨e.le,f.le⟩
  · rw [cross_profile hp hq (s := 0) ⟨le_rfl,zero_le_one⟩,
      cross_profile hp hq (s := 1) ⟨zero_le_one,le_rfl⟩]
    simp [edgeSeg,h,hp.1,hq.1]

private theorem cross_endpoint_pow (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hnx : x^n ≠ 0) (hny : y^n ≠ 0) :
    commonProfile (crossLeft x) (crossRight y) 0 ^ n = x^n ∧
    commonProfile (crossLeft x) (crossRight y) 1 ^ n = y^n := by
  by_cases hn : n = 0
  · simp [hn]
  have hx' : x ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨lt_of_le_of_ne hx.1 (fun e => hnx (by rw [← e,zero_pow hn])),hx.2⟩
  have hy' : y ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨lt_of_le_of_ne hy.1 (fun e => hny (by rw [← e,zero_pow hn])),hy.2⟩
  rw [(cross_endpoint hx' hy').1,(cross_endpoint hx' hy').2]
  exact ⟨rfl,rfl⟩

theorem cross_block_law_all (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1) (n m : ℕ) :
    let X := crossPair x y
    let Y := crossPair p q
    (plainBlocks X Y n m ↔ x^n = 0 ∨ y^n = 0 ∨ (x^n ≤ p^m ∧ y^n ≤ q^m)) ∧
    (sharedBlocks X Y n m ↔ x^n = 0 ∨ y^n = 0 ∨ (x^n ≤ p^m ∧ y^n ≤ q^m)) := by
  have f (h : sharedBlocks (crossPair x y) (crossPair p q) n m) :
      x^n = 0 ∨ y^n = 0 ∨ (x^n ≤ p^m ∧ y^n ≤ q^m) := by
    by_cases hnx : x^n = 0
    · exact Or.inl hnx
    by_cases hny : y^n = 0
    · exact Or.inr (Or.inl hny)
    have hu := shared_profile_order_all (crossLeft_state hx) (crossRight_state hy)
      (crossLeft_state hp) (crossRight_state hq) h
    obtain ⟨ex,ey⟩ := cross_endpoint_pow hx hy hnx hny
    obtain ⟨ep,eq⟩ := cross_endpoint_le hp hq
    have hn := profile_nn (crossLeft_state hp).1 (crossRight_state hq).1
    have h₀ : (0:ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl,zero_le_one⟩
    have h₁ : (1:ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one,le_rfl⟩
    right
    right
    rw [← ex,← ey]
    exact ⟨(hu 0 h₀).trans (pow_le_pow_left₀ (hn 0 h₀) ep m),
      (hu 1 h₁).trans (pow_le_pow_left₀ (hn 1 h₁) eq m)⟩
  have g (h : x^n = 0 ∨ y^n = 0 ∨ (x^n ≤ p^m ∧ y^n ≤ q^m)) :
      plainBlocks (crossPair x y) (crossPair p q) n m := by
    rcases h with h | h | h
    · exact cross_build_zero hx hy hp hq (Or.inl h)
    · exact cross_build_zero hx hy hp hq (Or.inr h)
    · exact cross_build hx hy hp hq h.1 h.2
  exact ⟨⟨fun h => f (ordinary_shared h),g⟩,⟨f,fun h => ordinary_shared (g h)⟩⟩

end QuantumCommon
