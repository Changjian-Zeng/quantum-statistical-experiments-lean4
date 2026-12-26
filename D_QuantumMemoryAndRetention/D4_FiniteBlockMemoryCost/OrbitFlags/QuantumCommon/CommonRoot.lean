import QuantumCommon.ProductOverlap
import QuantumCommon.OverlapLimit

/-! The limiting root of the maximum trace of a common positive substate
for two positive definite density matrices. -/
namespace QuantumCommon
open scoped ComplexOrder
open Matrix QCert Filter
variable {I : Type} [Fintype I] [DecidableEq I] {A B V : Sq I} {d : I → ℝ}

/-- Every simultaneous congruence representation gives the same limit. -/
theorem common_root_in_coordinates (ha : A.PosDef) (hb : B.PosDef)
    (ta : A.trace = 1) (tb : B.trace = 1)
    (hv : IsUnit V) (hd : ∀ i, 0 < d i)
    (ea : A = V * Vᴴ) (eb : B = V * diagonal (fun i => (d i : ℂ)) * Vᴴ) :
    ∃ s ∈ Set.Ioo (0:ℝ) 1, (∀ t, pressure (colMass V) d s ≤ pressure (colMass V) d t) ∧
      0 < pressure (colMass V) d s ∧
      Tendsto (fun n : ℕ => (maximalMass A B n) ^ (1 / (n:ℝ)))
        atTop (nhds (pressure (colMass V) d s)) := by
  obtain ⟨h₀,h₁⟩ := colMass_sums ta tb ea eb
  obtain ⟨s,hs,hmin,hP,hlim⟩ := overlap_root_limit (colMass_pos hv) hd h₀ h₁
  exact ⟨s,hs,hmin,hP,hlim _ (product_overlap_compare ha hb hv hd ea eb)⟩

/-- A single pair of normalized, strictly positive classical weights
controls the finite problem and computes its limiting root. -/
theorem faithful_common_root (ha : A.PosDef) (hb : B.PosDef)
    (ta : A.trace = 1) (tb : B.trace = 1) :
    ∃ p d : I → ℝ, (∀ i, 0 < p i) ∧ (∀ i, 0 < d i) ∧
      (∑ i, p i = 1) ∧ (∑ i, p i * d i = 1) ∧
      (∀ n, overlap p d n ≤ maximalMass A B n ∧ maximalMass A B n ≤ 2 * overlap p d n) ∧
      ∃ s ∈ Set.Ioo (0:ℝ) 1, (∀ t, pressure p d s ≤ pressure p d t) ∧
        0 < pressure p d s ∧
        Tendsto (fun n : ℕ => (maximalMass A B n) ^ (1 / (n:ℝ)))
          atTop (nhds (pressure p d s)) := by
  obtain ⟨V,d,hv,hd,ea,eb⟩ := exists_congruence_pair ha hb
  obtain ⟨h₀,h₁⟩ := colMass_sums ta tb ea eb
  exact ⟨colMass V,d,colMass_pos hv,hd,h₀,h₁,
    product_overlap_compare ha hb hv hd ea eb,
    common_root_in_coordinates ha hb ta tb hv hd ea eb⟩

end QuantumCommon
