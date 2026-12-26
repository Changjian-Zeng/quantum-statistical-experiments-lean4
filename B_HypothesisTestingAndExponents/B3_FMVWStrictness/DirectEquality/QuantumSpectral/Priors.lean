import QuantumSpectral.Saddle
import QuantumSpectral.PriorsCompact

/-! Least favorable mixtures for compact sets of hypotheses. -/
namespace QuantumSpectral
open Matrix Set

variable {m : ℕ}

private theorem trace_hull (U : Set (Mat (Fin m))) (R : Mat (Fin m)) (c : ℝ)
    (h : ∀ A ∈ U, (A * R).trace.re ≤ c) :
    ∀ A ∈ convexHull ℝ U, (A * R).trace.re ≤ c := by
  have lin : IsLinearMap ℝ (fun A : Mat (Fin m) => (A * R).trace.re) := by
    constructor
    · intro A B
      rw [Matrix.add_mul, trace_add, Complex.add_re]
    · intro a A
      rw [Matrix.smul_mul, trace_smul, Complex.smul_re]
  exact fun _ ha => convexHull_min (fun A hA => h A hA) (convex_halfSpace_le lin c) ha

theorem hull_risk_iff (U V : Set (Mat (Fin m))) (T : Mat (Fin m)) (c : ℝ) :
    (∀ A ∈ U, ∀ B ∈ V, risk A B T ≤ c) ↔
    ∀ A ∈ convexHull ℝ U, ∀ B ∈ convexHull ℝ V, risk A B T ≤ c := by
  unfold risk
  constructor
  · intro h A ha B hb
    have first (D : Mat (Fin m)) (hD : D ∈ V) :
        (A * (1-T)).trace.re + (D*T).trace.re ≤ c :=
      le_sub_iff_add_le.mp (trace_hull U (1-T) (c - (D*T).trace.re)
        (fun C hC => le_sub_iff_add_le.mpr (h C hC D hD)) A ha)
    exact le_sub_iff_add_le'.mp (trace_hull V T (c - (A*(1-T)).trace.re)
      (fun D hD => le_sub_iff_add_le'.mpr (first D hD)) B hb)
  · exact fun h A ha B hb => h A (subset_convexHull ℝ U ha) B (subset_convexHull ℝ V hb)

theorem prior_saddle (U V : Set (Mat (Fin m)))
    (nu : U.Nonempty) (ku : IsCompact U) (nv : V.Nonempty) (kv : IsCompact V) :
    ∃ T : Mat (Fin m), Eff T ∧ ∃ p ∈ convexHull ℝ U ×ˢ convexHull ℝ V,
      (∀ A ∈ U, ∀ B ∈ V, risk A B T ≤ risk p.1 p.2 T) ∧
      (∀ S, Eff S → risk p.1 p.2 T ≤ risk p.1 p.2 S) := by
  obtain ⟨T,ht,p,hp,worst,best⟩ := risk_saddle (convexHull ℝ U) (convexHull ℝ V)
    (nu.mono (subset_convexHull ℝ U)) (convex_convexHull ℝ U) (compact_hull ku)
    (nv.mono (subset_convexHull ℝ V)) (convex_convexHull ℝ V) (compact_hull kv)
  exact ⟨T,ht,p,hp,fun A ha B hb =>
    worst (A,B) ⟨subset_convexHull ℝ U ha,subset_convexHull ℝ V hb⟩,best⟩

end QuantumSpectral
