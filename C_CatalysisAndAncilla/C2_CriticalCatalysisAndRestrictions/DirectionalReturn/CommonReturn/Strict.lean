import GaussianCuts
import SymmetricReturn

noncomputable section
namespace CommonReturn
open LatticeReturn AuxiliaryRadius FlagCriteria.Radius QuantumCommon Real Filter Topology
set_option maxHeartbeats 1000000
variable {C D : Step} {J : ℝ}

theorem bounded_drop (h : Contact C D J) (d : ℕ)
    (gap : (d:ℝ)*J < log (sqrt (D.variance 0 / C.variance 0))) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, ∀ K : Register r, PairwiseAux K → information K ≤ M →
      ¬fixedBlocks C.diagonal D.diagonal K n (n-d) := by
  have hu := C.variance_pos 0
  have hv := D.variance_pos 0
  rw [log_sqrt (div_nonneg hv.le hu.le),log_div hv.ne' hu.ne'] at gap
  let δ := 1/C.variance 0 - 1/D.variance 0
  have hd : 0 < δ := sub_pos.mpr (one_div_lt_one_div_of_lt hu h.spread)
  let c := (log (D.variance 0)-log (C.variance 0))/2 - (d:ℝ)*J
  have hc : 0 < c := sub_pos.mpr gap
  let A := sqrt (c / δ)
  have ha : 0 < A := sqrt_pos.mpr (div_pos hc hd)
  have bound : (d:ℝ)*J ≤ exponent (C.variance 0) (D.variance 0) A := by
    change (d:ℝ)*J ≤ (log (D.variance 0)-log (C.variance 0))/2 - δ*(sqrt (c/δ))^2/2
    rw [sq_sqrt (div_pos hc hd).le,mul_div_cancel₀ _ hd.ne']
    dsimp [c]
    linarith
  have large : Tendsto (fun n : ℕ => sqrt (n:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [GaussianCuts.quantum_lower h d bound (A/4) (by linarith),
    large.eventually (eventually_gt_atTop (M/(A/4)))] with n cut lt
  intro r K hk le conv
  exact ((div_lt_iff₀' (show 0 < A/4 by positivity)).mp lt).not_ge
    ((cut r K ⟨hk,conv⟩).trans le)

theorem fixed_drop (h : Contact C D J) (d : ℕ)
    (gap : (d:ℝ)*J < log (sqrt (D.variance 0 / C.variance 0)))
    {r : ℕ} {K : Register r} (hk : PairwiseAux K) :
    ∀ᶠ n : ℕ in atTop, ¬fixedBlocks C.diagonal D.diagonal K n (n-d) := by
  filter_upwards [bounded_drop h d gap (information K)] with n cut
  exact cut r K hk le_rfl

theorem strict_drop (h : Contact C D J) {n r : ℕ} (hn : 0 < n)
    {K : Register r} (hk : PairwiseAux K) :
    ¬fixedBlocks C.diagonal D.diagonal K n n := by
  have gap : ((0:ℕ):ℝ)*J < log (sqrt (D.variance 0 / C.variance 0)) := by
    rw [Nat.cast_zero,zero_mul,log_sqrt (div_nonneg (D.variance_pos 0).le
      (C.variance_pos 0).le),log_div (D.variance_pos 0).ne' (C.variance_pos 0).ne']
    exact half_pos (sub_pos.mpr (log_lt_log (C.variance_pos 0) h.spread))
  obtain ⟨N,bad⟩ := eventually_atTop.1 (fixed_drop h 0 gap hk)
  intro conv
  have stable := fixed_stable C.diagonal D.diagonal K (fun i => (C.diagonal_state i).2)
    (fun i => (D.diagonal_state i).2)
  exact bad (n*N) (Nat.le_mul_of_pos_left N hn) (repeat_block stable conv N)

theorem bounded_max (h : Contact C D J) (hj : 0 < J) (k : ℕ) (hk : 2 ≤ k)
    (level : log (sqrt (D.variance 0 / C.variance 0)) = J*((k:ℝ)-1/2)) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, ∀ K : Register r, PairwiseAux K → information K ≤ M →
      ∀ m : ℕ, fixedBlocks C.diagonal D.diagonal K n m ↔ m ≤ n-k := by
  have gap : ((k-1:ℕ):ℝ)*J < log (sqrt (D.variance 0 / C.variance 0)) := by
    rw [level,Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one]
    linarith
  filter_upwards [bounded_drop h (k-1) gap M,SymmetricReturn.ordinary_max h hj k hk level,
    eventually_ge_atTop k] with n cut ordinary hn
  intro r K valid small m
  have stable := fixed_stable C.diagonal D.diagonal K (fun i => (C.diagonal_state i).2)
    (fun i => (D.diagonal_state i).2)
  constructor
  · intro conv
    by_contra! bad
    exact cut r K valid small (stable.down conv (by omega))
  · intro le
    exact exact_kron ((ordinary m).mpr le) (exact_id K)

end CommonReturn
