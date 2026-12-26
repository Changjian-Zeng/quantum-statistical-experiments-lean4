import QuantumSpectral.StrongDual
import QuantumSpectral.StrongWorst
import QuantumSpectral.StrongVariable
import QuantumSpectral.StrongInternal
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

open Set ZeroInterDuality
variable {S T : Set (Space m)} {n k : ℕ} {r p q s : ℝ}

open Filter Topology

/-- A single null label and a single affine bound certify the optimum. -/
theorem worst_contact (hs : StateFamily S) (ht : StateFamily T) (hc : IsCompact S) (r : ℝ) :
    IsGreatest {v : ℝ | ∃ X ∈ S, ∃ h ∈ Icc (0:ℝ) 1, ∃ b : ℝ,
      StrongBound {X} T h b ∧ v = h*r-b} (strongRate S T r) := by
  constructor
  · obtain ⟨X,hx,e⟩ := hardest_single hs ht hc r
    obtain ⟨h,hh,b,hb,z,_⟩ := strong_contact (hs.single hx) ht r
    exact ⟨X,hx,h,hh,b,hb,e.trans z⟩
  · rintro _ ⟨X,hx,h,_,b,hb,rfl⟩
    exact ((strong_bound_iff (hs.single hx) ht h b).mp hb r).trans
      (rate_mono hs ht (hs.single hx) ht (fun n =>
        best_restrict hs ht (hs.single hx) (singleton_subset_iff.mpr hx) (Subset.refl T) n le_rfl))

/-- A tested trajectory may choose new thresholds at each length.
The exponential guarantees, including the endpoint, are realized by physical effects. -/
def strongTrajectory (S T : Set (Space m)) (u : ℕ → ℝ) (a : ℝ) : Prop :=
  ∃ v : ℕ → ℝ, Tendsto v atTop (𝓝 a) ∧ ∀ᶠ n : ℕ in atTop,
    StrongFeasible S T n (u n) (Real.exp (-(n:ℝ)*v n))

theorem trajectory_iff (hs : StateFamily S) (ht : StateFamily T) {u : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 r)) (a : ℝ) :
    strongTrajectory S T u a ↔ strongRate S T r ≤ a := by
  let w (n : ℕ) := -Real.log (bestSuccess S T n (u n)) / n
  have hw : Tendsto w atTop (𝓝 (strongRate S T r)) := variable_rate hs ht hu
  constructor
  · rintro ⟨v,hv,h⟩
    apply le_of_tendsto_of_tendsto hw hv
    filter_upwards [eventually_gt_atTop (0:ℕ),h] with n hn h'
    have lg := Real.log_le_log (Real.exp_pos _) (h'.le_best hs)
    rw [Real.log_exp] at lg
    exact (div_le_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ) < n)).mpr (by linarith)
  · intro h
    have e : strongRate S T r + (a-strongRate S T r) = a := by ring
    refine ⟨fun n => w n + (a-strongRate S T r), ?_,?_⟩
    · simpa only [e] using hw.add (tendsto_const_nhds (x := a-strongRate S T r))
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      have hp : 0 < (n:ℝ) := by exact_mod_cast hn
      apply (best_realized hs ht n (u n)).weaken
      apply (Real.le_log_iff_exp_le (best_bounds hs ht n (u n)).1).mp
      have lo : w n ≤ w n+(a-strongRate S T r) := le_add_of_nonneg_right (sub_nonneg.mpr h)
      have b := (div_le_iff₀ hp).mp lo
      linarith

theorem sampled_contact (ht : StateFamily T) :
    ∃ F : ℕ → Set (Space m), (∀ n, TestSample T (F n) n (2*(n+1)^(m^2)) ∧
        (F n).ncard ≤ (n+1)^(m^2)) ∧
      ∀ S, StateFamily S → IsCompact S → ∀ r : ℝ,
      ∃ X ∈ S, ∃ h ∈ Icc (0:ℝ) 1, ∃ b : ℝ, StrongBound {X} T h b ∧
        strongRate S T r = h*r-b ∧ ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 r) →
          strongTrajectory S T u (h*r-b) ∧
          Tendsto (fun n : ℕ => -Real.log (bestSuccess S (F n) n (u n)) / n) atTop
            (𝓝 (h*r-b)) := by
  obtain ⟨F,hf,_⟩ := internal_moving ht
  refine ⟨F,hf,fun S hs hc r => ?_⟩
  obtain ⟨X,hx,h,hh,b,hb,e⟩ := (worst_contact hs ht hc r).1
  refine ⟨X,hx,h,hh,b,hb,e,fun u hu => ?_⟩
  rw [← e]
  exact ⟨(trajectory_iff hs ht hu _).mpr le_rfl,
    variable_sample_rate hs ht (by decide : 0 < 2) (fun n => (hf n).1) hu⟩

end QuantumSpectral
