import QuantumSpectral.StrongHull
import QuantumSpectral.StrongCap
import QuantumSpectral.CompactDominance
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

open Set ZeroInterDuality
variable {S T : Set (Space m)} {n k : ℕ} {r p q s : ℝ}

open Filter
variable {X : Space m} {a : ℝ}

theorem augmented_trial_bound (hx : X ∈ flatStates m) (ht : StateFamily T)
    (ha : a ≤ strongRate {X} T r) (hn : 0 < n) {f : Space m → ℝ} (hf : Trial m n f)
    (hu : ∀ Y ∈ augmentedTests T r, f Y ≤ 1) :
    f (Real.exp a • X) ≤ overhead m n := by
  have hs : StateFamily ({X} : Set (Space m)) := ⟨singleton_nonempty _,by rintro _ rfl; exact hx⟩
  obtain ⟨g,hg,eg⟩ := trial_cap hf (fun Z hz =>
    hf.subunit hn (fun Y hY => hu Y (Or.inl hY)) hz)
  have gd : StrongFeasible {X} T n r (g X) := by
    refine ⟨g,hg,by simp,?_⟩
    intro Y hy
    have q : g Y ≤ f Y := by
      rw [← eg _ (ht.2 Y hy).1]
      exact le_mul_of_one_le_left (hg.nonneg (ht.2 Y hy).1)
        (one_le_pow₀ (by simp))
    have b := hu _ (Or.inr ⟨Y,hy,rfl⟩)
    rw [hf.exp_scale (ht.2 Y hy).1] at b
    exact q.trans ((exp_equiv n r _).mp b)
  rw [hf.exp_scale hx.1,← eg X hx.1,mul_left_comm]
  exact mul_le_of_le_one_right (by unfold overhead; positivity) (rate_upper_test hs ht hn ha gd)

theorem augmented_trials (hx : X ∈ flatStates m) (ht : StateFamily T)
    (hc : IsCompact T) (ha : a ≤ strongRate {X} T r) :
    TrialMax (fun Y : ↥(augmentedTests T r) => Y.val) (Real.exp a • X) := by
  let K := ↥(augmentedTests T r)
  let A : K → Space m := fun Y => Y.val
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (augmented_compact ht hc r)
  let _ : Nonempty K := ⟨⟨X,Or.inl hx⟩⟩
  have ka : Continuous A := continuous_subtype_val
  have cy := augmented_pos ht r
  apply hit_to_max ka cy (hx.1.smul (Real.exp_pos a).le)
  intro ε he
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop (0:ℕ),poly_scale (2*m^2) he] with n hn hpoly
  intro f hf
  obtain ⟨z,_,hm⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := K))
    (hf.continuous ka cy).continuousOn
  refine ⟨z,?_⟩
  change f (Real.exp a • X) ≤ scale ε n * f z.val
  by_cases h : 0 < f z.val
  · have hu : ∀ Y ∈ augmentedTests T r, (f z.val)⁻¹ * f Y ≤ 1 := by
      intro Y hY
      apply (inv_mul_le_iff₀ h).mpr
      rw [mul_one]
      exact hm (mem_univ (⟨Y,hY⟩ : K))
    have u := augmented_trial_bound hx ht ha hn
      (hf.multiply (inv_pos.mpr h).le) hu
    rw [mul_comm]
    exact (inv_mul_le_iff₀ h).mp (u.trans hpoly)
  · have hz : f X ≤ 0 := (show f X ≤ f z.val from
      hm (mem_univ (⟨X,Or.inl hx⟩ : K))).trans (le_of_not_gt h)
    rw [hf.exp_scale hx.1]
    exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hz).trans
      (mul_nonneg (scale_pos ε n).le (hf.nonneg (cy z)))

/-- Exact equivalence at the endpoint, with one prior for every block length. -/
theorem strong_power (hx : X ∈ flatStates m) (ht : StateFamily T)
    (hc : IsCompact T) (r a : ℝ) :
    (a ≤ strongRate {X} T r ↔
      TrialMax (fun Y : ↥(augmentedTests T r) => Y.val) (Real.exp a • X)) ∧
    (a ≤ strongRate {X} T r ↔
      JointFinite (fun Y : ↥(augmentedTests T r) => Y.val) (Real.exp a • X)) ∧
    (a ≤ strongRate {X} T r ↔
      (let _ : MeasurableSpace ↥(augmentedTests T r) := borel _
       Measured (fun Y : ↥(augmentedTests T r) => Y.val) (Real.exp a • X))) := by
  let K := ↥(augmentedTests T r)
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (augmented_compact ht hc r)
  let _ : Nonempty K := ⟨⟨X,Or.inl hx⟩⟩
  let _ : MeasurableSpace K := borel _
  let _ : BorelSpace K := ⟨rfl⟩
  have out := compact_dominance (A := fun Y : K => Y.val) continuous_subtype_val
    (augmented_pos ht r) (hx.1.smul (Real.exp_pos a).le)
  have e : a ≤ strongRate {X} T r ↔
      TrialMax (fun Y : K => Y.val) (Real.exp a • X) :=
    ⟨augmented_trials hx ht hc,rate_from_trials hx ht⟩
  exact ⟨e,(e.trans out.1).trans out.2.1,e.trans out.1⟩

end QuantumSpectral
