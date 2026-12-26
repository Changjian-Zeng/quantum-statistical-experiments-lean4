import LatticeReturn.LocalLimit
import LatticeReturn.RateGap
import LatticeReturn.Zones
import LatticeReturn.TwoLetters

noncomputable section
namespace LatticeReturn
open Real Filter Topology AuxiliaryRadius FlagCriteria.Radius QuantumCommon Matrix BlockDiagMemory
open scoped Kronecker
variable {C D : Step} {J : ℝ}

theorem middle (h : Contact C D J) (d : ℕ) : Middle C D J d := by
  intro N a hn ha hx
  exact middle_comparison C.local_limit C.local_bound D.local_limit D.local_bound d hn
    (rate_gap h d N a hn ha hx)

theorem threshold_bounds (h : Contact C D J) (d : ℕ) (r : ℝ) (hr : 0 < r)
    (cmp : Comparison (C.variance 0) (D.variance 0) r ((d:ℝ)*J)) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℤ, 0 ≤ j → j ≤ ((n-d : ℕ) : ℤ) + nearest (r*√(n:ℝ)) →
      C.S n (nearest (r*√(n:ℝ))) j ≤ exp ((d:ℝ)*J) * D.S (n-d) (nearest (r*√(n:ℝ))) j :=
  integer_bounds h C.local_limit C.local_bound D.local_limit D.local_bound d (middle h d)
    r hr cmp

theorem implemented (h : Contact C D J) (d : ℕ) :
    Implemented C.diagonal D.diagonal d (C.variance 0) (D.variance 0) ((d:ℝ)*J) :=
  implemented_of_integer h d (threshold_bounds h d)

theorem actual_pair (h : Contact C D J) (d : ℕ) (r : ℝ) (hr : 0 < r)
    (cmp : Comparison (C.variance 0) (D.variance 0) r ((d:ℝ)*J)) :
    ∀ᶠ n : ℕ in atTop, available C.diagonal D.diagonal d n
      (classicalRegister (weights r n)) := by
  filter_upwards [threshold_bounds h d r hr cmp, eventually_ge_atTop d] with n tests hd
  refine ⟨classical_pair (rows r n),fixed_of_integer h (Nat.sub_le _ _) r hr ?_⟩
  rwa [Nat.sub_sub_self hd]

variable (h : Contact C D J) (hj : 0 < J) (hs : J ≤ 1/10)
    (k : ℕ) (hk : 2 ≤ k)
    (level : log (sqrt (D.variance 0 / C.variance 0)) = J*((k:ℝ)-1/2))
include h hj hs hk level

theorem paired_upper :
    PairUpper C.diagonal D.diagonal (k-1) (radius (C.variance 0) (D.variance 0) J) := by
  apply one_pair _ _ (C.variance_pos 0) h.spread hj hs k hk level
  simpa only [Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one] using implemented h (k-1)

theorem classical_upper :
    classicalUpper C.diagonal D.diagonal (k-1) (radius (C.variance 0) (D.variance 0) J) :=
  pair_to_classical _ _ (paired_upper h hj hs k hk level)

theorem remaining_cut :
    radiusLimit C.diagonal D.diagonal (k-1) (radius (C.variance 0) (D.variance 0) J) ↔
      lowerCuts C.diagonal D.diagonal (k-1) (radius (C.variance 0) (D.variance 0) J) :=
  upper_iff_limit _ _ (paired_upper h hj hs k hk level)

theorem joint_upper {U : Type} [Fintype U] [DecidableEq U]
    (T : Fin 2 → Matrix U U ℂ) (ht : ∀ i, (T i).trace = 1) :
    PairUpper (fun i => C.diagonal i ⊗ₖ T i) (fun i => D.diagonal i ⊗ₖ T i)
      (k-1) (radius (C.variance 0) (D.variance 0) J) := by
  apply one_pair _ _ (C.variance_pos 0) h.spread hj hs k hk level
  simpa only [Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one] using
    implemented_tensor T ht (implemented h (k-1))

omit h hj hs level in
theorem one_gain_family :
    ∃ (X Y : Step) (c : ℝ), Contact X Y c ∧ 0 < c ∧ c ≤ 1/10 ∧
      log (sqrt (Y.variance 0 / X.variance 0)) = c*((k:ℝ)-1/2) ∧
      Implemented X.diagonal Y.diagonal (k-1) (X.variance 0) (Y.variance 0) (((k:ℝ)-1)*c) ∧
      PairUpper X.diagonal Y.diagonal (k-1) (radius (X.variance 0) (Y.variance 0) c) ∧
      classicalUpper X.diagonal Y.diagonal (k-1) (radius (X.variance 0) (Y.variance 0) c) := by
  obtain ⟨X,Y,c,a,b,e,p⟩ := contact_family k hk
  refine ⟨X,Y,c,a,b,e,p,?_,paired_upper a b e k hk p,classical_upper a b e k hk p⟩
  simpa only [Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one] using implemented a (k-1)

end LatticeReturn
