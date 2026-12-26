import QuantumSpectral.PositiveWorst
import QuantumSpectral.StrongHull

noncomputable section
namespace QuantumSpectral.Positive
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

open Set ZeroInterDuality
variable {S T : Set (Space m)} {n k : ℕ} {r p q s : ℝ}

variable {X : Space m} {a : ℝ}

theorem augmented_compact (hx : X ∈ flatStates m) (ht : PositiveFamily T) (r : ℝ) :
    IsCompact (augmentedTests T r) := by
  have hd : StateFamily (flatStates m) := ⟨⟨X,hx⟩,fun _ h => h⟩
  have h : closure (flatStates m) = flatStates m :=
    Subset.antisymm (fun _ h => hd.closed_family.2 _ h) subset_closure
  have cp := hd.compact_closure
  rw [h] at cp
  exact cp.union (ht.compact.image (continuous_id.const_smul (Real.exp r)))

theorem augmented_pos (ht : PositiveFamily T) (r : ℝ) (Y : ↥(augmentedTests T r)) :
    Y.val.PosSemidef := by
  obtain ⟨Y,hY⟩ := Y
  rcases hY with hY|⟨Z,hZ,rfl⟩
  · exact hY.1
  · exact (ht.pos Z hZ).smul (Real.exp_pos _).le

theorem rate_upper_test (hs : StateFamily S) (ht : PositiveFamily T) (hn : 0 < n)
    (ha : a ≤ strongRate S T r) (hp : StrongFeasible S T n r p) :
    Real.exp ((n:ℝ)*a)*p ≤ 1 := by
  have e := (le_div_iff₀ (Nat.cast_pos (α := ℝ) |>.mpr hn)).mp
    (ha.trans (rate_block hs ht hn r))
  have h : p ≤ Real.exp (-((n:ℝ)*a)) :=
    (hp.le_best hs).trans ((Real.log_le_iff_le_exp (best_bounds hs ht n r).1).mp (by linarith))
  apply (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans
  rw [← Real.exp_add, add_neg_cancel,Real.exp_zero]

theorem rate_from_trials (hx : X ∈ flatStates m) (ht : PositiveFamily T)
    (h : TrialMax (fun Y : ↥(augmentedTests T r) => Y.val) (Real.exp a • X)) :
    a ≤ strongRate {X} T r := by
  have hs : StateFamily ({X} : Set (Space m)) := ⟨singleton_nonempty _,by rintro _ rfl; exact hx⟩
  by_contra! lt
  obtain ⟨k,hk,p,hp,f,hf,lo,hi⟩ := (rate_strict hs ht).mp lt
  obtain ⟨⟨Y,hY⟩,hy⟩ := h k f hf.trial
  rw [hf.trial.exp_scale hx.1] at hy
  apply hp.not_ge
  apply (lo X rfl).trans
  apply (exp_equiv k a (f X)).mp
  apply hy.trans
  rcases hY with y|⟨Z,hZ,rfl⟩
  · exact (hf.bounds y.1 y.2).2
  · change f (Real.exp r • Z) ≤ 1
    rw [hf.trial.exp_scale (ht.pos Z hZ)]
    exact (exp_equiv _ _ _).mpr (hi Z hZ)

end QuantumSpectral.Positive
