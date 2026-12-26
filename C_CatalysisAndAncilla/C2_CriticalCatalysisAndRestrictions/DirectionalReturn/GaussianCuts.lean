import GaussianTest
import GaussianWords
import MeasuredRadius
import LatticeReturn

noncomputable section
namespace GaussianCuts
open Real Filter Topology LatticeReturn AuxiliaryRadius FlagCriteria.Radius QuantumCommon
open scoped Kronecker
set_option maxHeartbeats 1500000

variable {C D : Step} {J A : ℝ}

/-- The input and output words have the same tilt. The measurement test can
therefore be compared on their original integer grid. -/
theorem channel_grid (h : Contact C D J) {d n : ℕ} (hd : d ≤ n)
    {k : ℕ} {K : Register k} (hk : available C.diagonal D.diagonal d n K)
    {l : ℝ} (hl : 0 ≤ l) (hu : l ≤ 1/2) :
    ∃ g : ℝ → ℝ, Score l (exp (-information K)) g ∧
      average C n (probe g) ≤ exp ((d:ℝ)*J) * average D (n-d) (probe g) := by
  obtain ⟨a,Φ,H⟩ := hk
  change ∀ i, Φ.apply (BlockDiagMemory.tensorPowerMat (rows C i) n ⊗ₖ K i) =
    BlockDiagMemory.tensorPowerMat (rows D i) (n-d) ⊗ₖ K i at H
  simp only [powers] at H
  have p := H 0
  have q := H 1
  simp only [ite_true,one_ne_zero,ite_false] at p q
  obtain ⟨p₀,p₁,p₂,p₃,cmp⟩ := MeasuredRadius.channel_test hl hu (pos C n (1/2))
    (pos C n (-(1/2))) (pos D (n-d) (1/2)) (pos D (n-d) (-(1/2))) a Φ p q
  let g := fun t => MeasuredRadius.G l t (K 0) (K 1)
  refine ⟨g,⟨p₀,p₁,p₂,p₃⟩,?_⟩
  have e := cmp 0
  rw [readout C h.left n g,readout D h.right (n-d) g] at e
  apply le_of_mul_le_mul_left _ (exp_pos (-(n:ℝ)*J))
  rw [← mul_assoc,← exp_add,show -(n:ℝ)*J + (d:ℝ)*J = -((n-d:ℕ):ℝ)*J by
    rw [Nat.cast_sub hd]; ring]
  exact e

/-- Uniform in the dimension, spectrum and choice of the returned register. -/
theorem quantum_lower (h : Contact C D J) (d : ℕ)
    (bound : (d:ℝ)*J ≤ exponent (C.variance 0) (D.variance 0) A) :
    lowerCuts C.diagonal D.diagonal d A := by
  intro b hb
  by_cases hp : 0 ≤ b
  · obtain ⟨l,hl,hu,cut⟩ := lower_test h.spread d bound hp hb
    filter_upwards [cut,eventually_ge_atTop d] with n hn hd
    intro k K hk
    obtain ⟨g,hg,w⟩ := channel_grid h hd hk hl.le hu
    exact (neg_lt_neg_iff.mp (exp_lt_exp.mp (hn _ g hg w))).le
  exact Eventually.of_forall fun _ _ _ hk =>
    (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hp) (sqrt_nonneg _)).trans
      (information_nonneg hk.1)

/-- Whenever a strict two-point comparison is available at this radius, the
quantum lower bound identifies the physical optimum. -/
theorem exact_radius (h : Contact C D J) (d : ℕ) (ha : 0 ≤ A)
    (size : A^2 < C.variance 0 * D.variance 0 / (C.variance 0 + D.variance 0))
    (level : exponent (C.variance 0) (D.variance 0) A = (d:ℝ)*J) :
    PairUpper C.diagonal D.diagonal d A ∧ radiusLimit C.diagonal D.diagonal d A := by
  have e := pair_upper _ _ (C.variance_pos 0) h.spread ha size level (implemented h d)
  exact ⟨e,radius_of_cuts _ _ d (quantum_lower h d level.ge) (pair_to_classical _ _ e)⟩

theorem gain_limit (h : Contact C D J) (hj : 0 < J) (hs : J ≤ 1/10)
    (k : ℕ) (hk : 2 ≤ k)
    (level : log (sqrt (D.variance 0 / C.variance 0)) = J*((k:ℝ)-1/2)) :
    radiusLimit C.diagonal D.diagonal (k-1) (radius (C.variance 0) (D.variance 0) J) := by
  apply (remaining_cut h hj hs k hk level).mpr
  apply quantum_lower h
  have hu := C.variance_pos 0
  have hv := D.variance_pos 0
  have hd := sub_pos.mpr (one_div_lt_one_div_of_lt hu h.spread)
  rw [log_sqrt (by positivity),log_div hv.ne' hu.ne'] at level
  rw [exponent,radius,sq_sqrt (div_pos hj hd).le,mul_div_cancel₀ _ hd.ne',
    Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one]
  linarith

open LatticeReturn.Family

theorem concrete_limit (k : ℕ) (hk : 2 ≤ k) :
    ∃ (B : ℕ) (a : ℝ) (hb : 1 < (B:ℝ)) (ha : 0 < a) (ha' : a < 1),
      let C := spread B a hb ha ha'
      Contact C base cost ∧ C.variance 0 = target k ∧
      PairUpper C.diagonal base.diagonal (k-1) (radius (target k) (1/2) cost) ∧
      radiusLimit C.diagonal base.diagonal (k-1) (radius (target k) (1/2) cost) := by
  obtain ⟨B,a,hb,ha,ha',c,u,_,up,_⟩ := concrete_family k hk
  refine ⟨B,a,hb,ha,ha',c,u,up,?_⟩
  have e := gain_limit c cost_pos cost_small k hk (by rw [base_var,u,target_eq])
  rwa [u,base_var] at e

end GaussianCuts