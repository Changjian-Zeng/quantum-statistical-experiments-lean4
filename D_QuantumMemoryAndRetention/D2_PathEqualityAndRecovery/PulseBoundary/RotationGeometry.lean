import InitialVelocity

noncomputable section
namespace LieMemory
open Matrix NormedSpace Module MeasureTheory Metric BlockDiagMemory
open scoped Matrix.Norms.Frobenius
variable {h d p : ℕ} {σ : Space d} {x₀ : Coordinates p}

theorem exponential_formula {H : Space d} {Y : Fin p → Space d}
    (hH : H.IsHermitian) (hy : ∀ i, (Y i).IsHermitian) (σ : Space d)
    (t : ℝ) (x : Coordinates p) :
    rotated (exponentialMotion H Y) σ t x =
      exp (t • (Complex.I • affineMotion H Y x)) * σ *
      exp ((-t) • (Complex.I • affineMotion H Y x)) := by
  unfold rotated exponentialMotion
  rw [← Matrix.exp_conjTranspose,conjTranspose_smul,star_trivial,conjTranspose_smul,
    (affine_hermitian hH hy x).eq,Complex.star_def,Complex.conj_I,neg_smul,smul_neg,neg_smul]

theorem path_separation {U : ℝ → Coordinates p → Space d} {L : Coordinates p → Space d}
    {Y : Fin p → Space d}
    (li : LinearIndependent ℝ (fun j => action (Y j) σ))
    (smooth : ContDiffAt ℝ 2 U.uncurry (0,x₀)) (init : ∀ x, U 0 x = 1)
    (du : ∀ x, HasDerivAt (fun t => U t x) (Complex.I • L x) 0)
    (herm : ∀ x, (L x).IsHermitian) (dL : HasFDerivAt L (tangent Y) x₀) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ SeparatedOn (rotated U σ) x₀ δ c := by
  obtain ⟨_,reg,eq⟩ := path_regular σ smooth init du herm dL
  obtain ⟨δ,c,hδ,hc,sep⟩ := tangent_separation li reg
  rw [← eq]
  exact ⟨δ,c,hδ,hc,sep σ⟩

theorem path_small_ball {U : ℝ → Coordinates p → Space d} {L : Coordinates p → Space d}
    {Y : Fin p → Space d}
    (li : LinearIndependent ℝ (fun j => action (Y j) σ))
    (smooth : ContDiffAt ℝ 2 U.uncurry (0,x₀)) (init : ∀ x, U 0 x = 1)
    (du : ∀ x, HasDerivAt (fun t => U t x) (Complex.I • L x) 0)
    (herm : ∀ x, (L x).IsHermitian) (dL : HasFDerivAt L (tangent Y) x₀) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧
    ∀ (μ : Measure (Coordinates p)) (ν : Measure ℝ)
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (τ r D : ℝ), 0 < τ → 2*τ ≤ δ → 0 ≤ r → 0 ≤ D →
      μ ≤ ENNReal.ofReal D • volume → (∀ᵐ x ∂μ, x ∈ closedBall x₀ δ) →
      (∀ᵐ t ∂ν, t ∈ Set.Icc τ (2*τ)) →
      ∀ (s : Set (ℝ × Coordinates p)), MeasurableSet s →
      ∀ z : Space d, (∀ u ∈ s, dist (rotated U σ u.1 u.2) z ≤ r) →
      (ν.prod μ).real s ≤ D * (4*r/(c*τ))^p := by
  obtain ⟨δ,c,hδ,hc,sep⟩ := path_separation li smooth init du herm dL
  refine ⟨δ,c,hδ,hc,?_⟩
  intro μ ν _ _ τ r D ht hw hr hD density cover time s hs z close
  exact moving_measure sep hc ht hw hr hD density cover time s hs z close

theorem gibbs_affine_geometry {X : Fin h → Space d} (hf : ∀ i, IsFaithfulState (X i))
    (a : Fin h) (V : Set (directions X a)) (op : IsOpen V) (ne : V.Nonempty) :
    let p := 2 * exponent X a
    ∃ w ∈ V, ∃ Y : Fin p → directions X a, let H := anchor (X a) + w.val
      let σ := gibbs H
      IsFaithfulState σ ∧ LinearIndependent ℝ (fun j => action (Y j).val σ) ∧
      ∀ x₀ : Coordinates p, ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧
        SeparatedOn (rotated (exponentialMotion H (fun j => (Y j).val)) σ) x₀ δ c := by
  obtain ⟨w,hw,Y,hσ,li,geo⟩ := gibbs_geometry hf a V op ne
  refine ⟨w,hw,Y,hσ,li,?_⟩
  intro x₀
  have hy : ∀ j, (Y j).val.IsHermitian :=
    fun j => generated_hermitian X a (stable_subset _ _ (Y j).property)
  obtain ⟨_,reg,eq⟩ := exponential_regular (slice_hermitian X a w) hy
    (gibbs (anchor (X a) + w.val)) x₀
  rw [← eq]
  exact geo x₀ _ reg

theorem path_test_bound {e : ℕ} {x : Coordinates (2*e)}
    {U : ℝ → Coordinates (2*e) → Space d} {L : Coordinates (2*e) → Space d}
    {Y : Fin (2*e) → Space d}
    (li : LinearIndependent ℝ (fun j => action (Y j) σ))
    (smooth : ContDiffAt ℝ 2 U.uncurry (0,x)) (init : ∀ y, U 0 y = 1)
    (du : ∀ y, HasDerivAt (fun t => U t y) (Complex.I • L y) 0)
    (herm : ∀ y, (L y).IsHermitian) (dL : HasFDerivAt L (tangent Y) x) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ (A D q : ℝ), 0 ≤ D → 0 < q →
      ∀ (n m k : ℕ) (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
        (Φ : CPTPMap α β) (S : Rotation Φ n m e (rotated U σ) x δ A D q),
        S.Accurate → (∀ j, (Φ.kraus j).rank ≤ k) →
        (m:ℝ)^e ≤ 4 * (D * (4*A/(c*q))^(2*e)) * (((n-m:ℕ):ℝ)+1)^(3*e) * k := by
  obtain ⟨δ,c,hδ,hc,sep⟩ := path_separation li smooth init du herm dL
  refine ⟨δ,c,hδ,hc,?_⟩
  intro A D q hD hq n m k α β _ _ _ _ Φ S ok hr
  exact ((S.recorded ok).toProjected sep hc hD hq).lower hr

end LieMemory
