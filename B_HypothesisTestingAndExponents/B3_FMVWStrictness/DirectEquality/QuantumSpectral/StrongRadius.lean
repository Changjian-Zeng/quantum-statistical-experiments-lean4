import QuantumSpectral.StrongPower
import QuantumSpectral.StrongIntegral
import QuantumSpectral.StrongVariable
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

open Set ZeroInterDuality
variable {S T : Set (Space m)} {n k : ℕ} {r p q s : ℝ}

open Filter Topology MeasureTheory
open scoped Matrix.Norms.Frobenius
variable {X : Space m}

/-- The measure lives on the augmented family. It is chosen once for all lengths. -/
def PowerAverage (T : Set (Space m)) (r : ℝ) (C : Space m) : Prop :=
  let _ : MeasurableSpace ↥(augmentedTests T r) := borel _
  ∃ μ : ProbabilityMeasure ↥(augmentedTests T r), ∀ n : ℕ, matTensorPow C n ≤
    ∫ Y, matTensorPow Y.val n ∂(μ : Measure ↥(augmentedTests T r))

theorem strong_operator (hx : X ∈ flatStates m) (ht : StateFamily T)
    (hc : IsCompact T) (r a : ℝ) :
    a ≤ strongRate {X} T r ↔ PowerAverage T r (Real.exp a • X) := by
  let K := ↥(augmentedTests T r)
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (augmented_compact ht hc r)
  let _ : Nonempty K := ⟨⟨X,Or.inl hx⟩⟩
  let _ : MeasurableSpace K := borel _
  let _ : BorelSpace K := ⟨rfl⟩
  exact (strong_power hx ht hc r a).2.2.trans
    (measured_operator (A := fun Y : K => Y.val) continuous_subtype_val
      (augmented_pos ht r) (hx.1.smul (Real.exp_pos a).le))

def admissibleScales (S T : Set (Space m)) (r : ℝ) : Set ℝ :=
  {t | 0 < t ∧ ∃ X ∈ S, PowerAverage T r (t • X)}

theorem greatest_scale (hs : StateFamily S) (ht : StateFamily T)
    (cs : IsCompact S) (ct : IsCompact T) (r : ℝ) :
    IsGreatest (admissibleScales S T r) (Real.exp (strongRate S T r)) := by
  constructor
  · obtain ⟨X,hx,e⟩ := hardest_single hs ht cs r
    exact ⟨Real.exp_pos _,X,hx,(strong_operator (X := X) (hs.2 X hx) ht ct r _).mp e.le⟩
  · rintro t ⟨hp,X,hx,h⟩
    have l := (strong_operator (X := X) (hs.2 X hx) ht ct r (Real.log t)).mpr
      (by rwa [Real.exp_log hp])
    apply (Real.log_le_iff_le_exp hp).mp
    exact l.trans (rate_mono hs ht (hs.single hx) ht (fun n =>
      best_restrict hs ht (hs.single hx) (singleton_subset_iff.mpr hx) (Subset.refl T) n le_rfl))

theorem strong_formula (hs : StateFamily S) (ht : StateFamily T)
    (cs : IsCompact S) (ct : IsCompact T) (r : ℝ) :
    sSup (admissibleScales S T r) ∈ admissibleScales S T r ∧
    strongRate S T r = Real.log (sSup (admissibleScales S T r)) ∧
    ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 r) →
      Tendsto (fun n : ℕ => -Real.log (bestSuccess S T n (u n)) / n) atTop
        (𝓝 (Real.log (sSup (admissibleScales S T r)))) := by
  have g := greatest_scale hs ht cs ct r
  rw [g.csSup_eq, Real.log_exp]
  exact ⟨g.1,rfl,fun _ h => variable_rate hs ht h⟩

theorem strong_closure_formula (hs : StateFamily S) (ht : StateFamily T) (r : ℝ) :
    IsGreatest (admissibleScales (closure S) (closure T) r) (Real.exp (strongRate S T r)) := by
  simpa only [rate_closure hs ht] using greatest_scale hs.closed_family ht.closed_family
    hs.compact_closure ht.compact_closure r

end QuantumSpectral
