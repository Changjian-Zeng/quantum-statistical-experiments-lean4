import QuantumSpectral.GramHull

noncomputable section
namespace QuantumSpectral.Positive
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

open ZeroInterDuality Set MeasureTheory Filter Topology
open scoped Matrix.Norms.Frobenius

variable {S T : Set (Space m)} {X : Space m} {r : ℝ}

/-- All dilations with a point of the source family in the dilated polynomial hull. -/
def dilations (S T : Set (Space m)) (r : ℝ) : Set ℝ :=
  {u | 0 < u ∧ ∃ X : Space m, X*Xᴴ ∈ S ∧
    u⁻¹ • X ∈ hull (gramSet (augmentedTests T r))}

theorem scaled_hull (hx : X*Xᴴ ∈ flatStates m)
    (ht : PositiveFamily T) (r : ℝ) {u : ℝ} (hu : 0 < u) :
    u⁻¹ • X ∈ hull (gramSet (augmentedTests T r)) ↔
      Real.exp (-(strongRate {X*Xᴴ} T r)/2) ≤ u := by
  have e : (u⁻¹ • X)*(u⁻¹ • X)ᴴ = Real.exp (-(Real.log u + Real.log u)) • (X*Xᴴ) := by
    rw [conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      Real.exp_neg,Real.exp_add,Real.exp_log hu,mul_inv]
  rw [gram_rate hx ht r _ e,← Real.log_le_log_iff (Real.exp_pos _) hu,Real.log_exp]
  constructor <;> intro h <;> linarith

theorem least_dilation (hs : StateFamily S) (ht : PositiveFamily T)
    (cs : IsCompact S) (r : ℝ) :
    IsLeast (dilations S T r) (Real.exp (-(strongRate S T r)/2)) := by
  constructor
  · obtain ⟨A,ha,e⟩ := hardest_single hs ht cs r
    obtain ⟨X,rfl⟩ := gram_root (hs.2 _ ha).1
    refine ⟨Real.exp_pos _,X,ha,(scaled_hull (hs.2 _ ha) ht _ (Real.exp_pos _)).mpr ?_⟩
    rw [e]
  · rintro u ⟨hu,X,hx,h⟩
    apply le_trans _ ((scaled_hull (hs.2 _ hx) ht _ hu).mp h)
    have l := rate_mono hs ht (hs.single hx) ht (r := r) (fun n =>
      best_restrict hs ht (hs.single hx) (singleton_subset_iff.mpr hx) (Subset.refl T) n le_rfl)
    exact Real.exp_le_exp.mpr (by linarith)

theorem common_extremizer (hs : StateFamily S) (ht : PositiveFamily T)
    (cs : IsCompact S) (r : ℝ) :
    let K := ↥(augmentedTests T r)
    let _ : MeasurableSpace K := borel _
    let a := strongRate S T r
    let u := Real.exp (-a/2)
    IsLeast (dilations S T r) u ∧ IsGreatest (admissibleScales S T r) (Real.exp a) ∧
    ∃ X : Space m, X*Xᴴ ∈ S ∧ strongRate {X*Xᴴ} T r = a ∧
      u⁻¹ • X ∈ hull (gramSet (augmentedTests T r)) ∧
      ∃ μ : ProbabilityMeasure K,
        (∀ v ∈ ratios (fun Y : K => Y.val) (Real.exp a • (X*Xᴴ)),
          ExactLog (μ : Measure K) v) ∧
        ∀ n : ℕ, matTensorPow (Real.exp a • (X*Xᴴ)) n ≤
          ∫ Y, matTensorPow Y.val n ∂(μ : Measure K) := by
  obtain ⟨A,ha,e⟩ := hardest_single hs ht cs r
  obtain ⟨X,rfl⟩ := gram_root (hs.2 _ ha).1
  refine ⟨least_dilation hs ht cs r,greatest_scale hs ht cs r,X,ha,e.symm,
    (scaled_hull (hs.2 _ ha) ht _ (Real.exp_pos _)).mpr ?_,
    (exact_prior (hs.2 _ ha) ht r _).mp e.le⟩
  rw [e]

theorem gram_formula (hs : StateFamily S) (ht : PositiveFamily T)
    (cs : IsCompact S) (r : ℝ) :
    sInf (dilations S T r) ∈ dilations S T r ∧
    strongRate S T r = -2 * Real.log (sInf (dilations S T r)) ∧
    ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 r) →
      Tendsto (fun n : ℕ => -Real.log (bestSuccess S T n (u n)) / n) atTop
        (𝓝 (-2 * Real.log (sInf (dilations S T r)))) := by
  have l := least_dilation hs ht cs r
  rw [l.csInf_eq,Real.log_exp,show -2 * (-(strongRate S T r)/2) = strongRate S T r by ring]
  exact ⟨l.1,rfl,fun _ hu => variable_rate hs ht hu⟩

end QuantumSpectral.Positive
