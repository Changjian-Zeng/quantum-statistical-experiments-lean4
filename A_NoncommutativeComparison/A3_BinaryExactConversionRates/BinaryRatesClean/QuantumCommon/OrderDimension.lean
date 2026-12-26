import QuantumCommon.OrderHeat
import QuantumCommon.OrderShortWalk
import QuantumCommon.OrderShortWalkLift
import QuantumCommon.WalkCritical

/-! Dimension lower bounds for arbitrary nonorthogonal auxiliary
states. No commutativity or uniform spectral gap is assumed. -/
namespace QuantumCommon
open QCert Matrix Real BlockDiagMemory Filter
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B P : Sq I} {K L S : Sq J} {x y a s : ℝ} {n m : ℕ}

theorem walk_dimension_lower (hx : x ∈ Set.Ioc (0:ℝ) 1)
    (hk : IsQuantumState K) (hl : IsQuantumState L) (hne : K*L ≠ 0)
    (h : fixedBlocks (crossPair x x) (binaryRows criticalA criticalB)
      (binaryRows K L) n m) :
    √((m:ℝ)+1) * x^n ≤ (4/5)^m * (8*(Fintype.card J:ℝ)) := by
  obtain ⟨R,V,hr,hv,_,_,hlower,z,hpos,hmax⟩ := short_walk_lift hx hk hl hne h
  obtain ⟨u,v,hu,hv',hc⟩ := short_walk hr hv
  let f (k : ℕ) (a : ℤ) := walkMass (tpow criticalA k ⊗ₖ R) (tpow criticalB k ⊗ₖ V) a
  have ef : f 0 = walkMass R V := funext (walk_empty R V)
  have step (k : ℕ) (a : ℤ) : f (k+1) a ≤ 2/5 * (f k (a+1) + f k (a-1)) := by
    change walkMass ((criticalA ⊗ₖ tpow criticalA k) ⊗ₖ R)
      ((criticalB ⊗ₖ tpow criticalB k) ⊗ₖ V) a ≤ _
    rw [walk_assoc]
    exact walk_step ((tpow_psd criticalA_state.1 k).kronecker hr)
      ((tpow_psd criticalB_state.1 k).kronecker hv) _
  apply heat_dimension f step (z:=z)
  · rwa [ef]
  · intro a
    rw [ef]
    apply le_trans _ (hc a).1
    apply Finset.sum_nonneg
    intro i _
    exact le_min (mul_nonneg (hu i) (by positivity)) (mul_nonneg (hv' i) (by positivity))
  · rw [ef]
    exact scale_walk_sum u v (walkMass R V) hu hv' hc hpos.le hmax
  · rw [ef]
    exact hlower z

theorem walk_repeated_lower (hx : x ∈ Set.Ioc (0:ℝ) 1)
    (hk : IsQuantumState K) (hl : IsQuantumState L) (hne : K*L ≠ 0)
    (h : fixedBlocks (crossPair x x) (binaryRows criticalA criticalB)
      (binaryRows K L) n m) (k : ℕ) :
    √(((m*k:ℕ):ℝ)+1) * x^(n*k) ≤ (4/5)^(m*k) * (8*(Fintype.card J:ℝ)) := by
  have hsrc : ∀ i, (crossPair x x i).trace = 1 := by
    intro i
    fin_cases i
    · exact (crossLeft_state ⟨hx.1.le,hx.2⟩).2
    · exact (crossRight_state ⟨hx.1.le,hx.2⟩).2
  have htgt : ∀ i, (binaryRows criticalA criticalB i).trace = 1 := by
    intro i
    fin_cases i
    · exact criticalA_state.2
    · exact criticalB_state.2
  exact walk_dimension_lower hx hk hl hne (repeat_block (fixed_stable _ _ _ hsrc htgt) h k)

theorem walk_slack_bound {r : ℝ} (hr : 0 < r)
    (hk : IsQuantumState K) (hl : IsQuantumState L) (hne : K*L ≠ 0)
    (h : fixedBlocks (crossPair ((4/5)^r) ((4/5)^r)) (binaryRows criticalA criticalB)
      (binaryRows K L) n m) (k : ℕ) (hδ : (r*n-m)*k ≤ 1) :
    (m:ℝ)*k + 1 ≤ 100 * (Fintype.card J:ℝ)^2 := by
  have hx : (4/5:ℝ)^r ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos (by norm_num) r,(Real.rpow_lt_one (by norm_num) (by norm_num) hr).le⟩
  have hu := walk_repeated_lower hx hk hl hne h k
  have hp : (4/5:ℝ)^(m*k) * (4/5) ≤ ((4/5:ℝ)^r)^(n*k) := by
    rw [← pow_succ,← Real.rpow_natCast,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 4/5)]
    apply Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
    push_cast
    linarith
  have hsq : √(((m*k:ℕ):ℝ)+1) ≤ 10 * (Fintype.card J:ℝ) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ)< (4/5)^(m*k) * (4/5) by positivity)
    rw [mul_comm _ (√_)]
    apply le_trans (mul_le_mul_of_nonneg_left hp (by positivity)) (hu.trans_eq ?_)
    ring
  rw [Nat.cast_mul] at hsq
  have ht := pow_le_pow_left₀ (by positivity) hsq 2
  rw [Real.sq_sqrt (by positivity)] at ht
  exact ht.trans_eq (by ring)

end QuantumCommon
