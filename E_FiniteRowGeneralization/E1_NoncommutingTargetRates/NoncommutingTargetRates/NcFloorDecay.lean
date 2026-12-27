import NcFloorLower

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert Real Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {a γ d : ℝ} {m : ℕ}

theorem floor_decay_bound (hm : 16 ≤ a*m) (hg : γ ≤ 1/2)
    (hr : -log (1-γ) ≤ a/8) (hd : |d-1| ≤ 2 * exp (-a*m)) :
    (1 + 2*exp (-a*m)) * (exp (-a*m) * (((1-γ)⁻¹)^m * exp (a*m/4))) ≤ d-1/2 := by
  have hp : 0 < 1-γ := by linarith
  have he : exp (-a*m) ≤ 1/16 := by
    rw [neg_mul,exp_neg,one_div]
    exact (inv_le_inv₀ (exp_pos _) (by norm_num : (0:ℝ) < 16)).mpr
      (by linarith [add_one_le_exp (a*m)])
  have h₁ : exp (-a*m) * (((1-γ)⁻¹)^m * exp (a*m/4)) ≤ 1/8 := by
    have hf : (1-γ)⁻¹ = exp (-log (1-γ)) := by rw [exp_neg,exp_log hp]
    rw [hf,← exp_nat_mul,← exp_add,← exp_add]
    have hr' := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) m)
    apply le_trans (b := exp (-8))
    · rw [exp_le_exp]; linarith
    rw [exp_neg,one_div]
    exact (inv_le_inv₀ (exp_pos _) (by norm_num : (0:ℝ) < 8)).mpr
      (by linarith [add_one_le_exp 8])
  apply le_trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
  linarith [(abs_le.mp hd).1]

theorem floor_decay_eventually (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, 16 ≤ a*m := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (16/a))] with m hm
  exact (div_le_iff₀' ha).mp hm

variable {U R ι κ : Type} [Fintype ι] [Fintype κ] [Fintype R] [Fintype U]
  [DecidableEq U] [DecidableEq R]

theorem floor_mix_decay (Q : Type) [Fintype Q] [DecidableEq Q] (h : U)
    (γ : ℝ) (q : ι → ℝ) (p : ι → κ → ℝ) (T : ι → κ → Super m U R Unit)
    (hg : 0 < γ) (hg' : γ ≤ 1/2)
    (hh : (choiOnPairs (ActionMap (FloorMix Q h γ q p T))).IsHermitian)
    (hm : 16 ≤ a*m) (hr : -log (1-γ) ≤ a/8)
    (hd : |(∑ i, q i)-1| ≤ 2 * exp (-a*m))
    (hq : ∑ i, |q i| ≤ 1 + 2*exp (-a*m))
    (hp : ∀ i, ∑ j, p i j ≤ exp (-a*m)) (h₀ : ∀ i j, 0 ≤ p i j)
    (hT : ∀ i j, 0 < p i j → Nu (FloorRate (U ⊕ Q) γ) (T i j) ≤ exp (a*m/4)) :
    (1/2:ℝ) • choiOnPairs (ActionMap (FloorSuper m U Q R γ)) ≤
      choiOnPairs (ActionMap (FloorMix Q h γ q p T)) :=
  floor_mix_lower Q h γ q p T hg hg' hh hq hp h₀ (exp_pos _).le (exp_pos _).le hT
    (floor_decay_bound hm hg' hr hd)

end NoncommutingTargetRates
