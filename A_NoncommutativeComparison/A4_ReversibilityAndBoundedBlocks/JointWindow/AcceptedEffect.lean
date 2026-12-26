import LocalVolume

noncomputable section
namespace LieMemory
open Matrix Module MeasureTheory Metric Filter BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.Frobenius

variable {d h n m e : ℕ} {A D q c δ : ℝ}
  {ι ο : Type} [Fintype ι] [Fintype ο] [DecidableEq ι] [DecidableEq ο]

theorem gibbs_geometry {X : Fin h → Space d} (hf : ∀ i, IsFaithfulState (X i)) (a : Fin h)
    (U : Set (directions X a)) (op : IsOpen U) (ne : U.Nonempty) :
    let p := 2 * exponent X a
    ∃ w ∈ U, ∃ Y : Fin p → directions X a, let σ := gibbs (anchor (X a) + w.val)
      IsFaithfulState σ ∧ LinearIndependent ℝ (fun j => action (Y j).val σ) ∧
      ∀ (x₀ : Coordinates p) (f : ℝ → Coordinates p → Space d),
      RegularAt f x₀ (tangent (fun j => action (Y j).val σ)) →
      ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ SeparatedOn (movingPoint σ f) x₀ δ c := by
  obtain ⟨w,hw,faith,_,_,Y,li⟩ := gibbs_open_rank hf a U op ne
  refine ⟨w,hw,Y,faith,li,?_⟩
  intro x₀ f reg
  obtain ⟨δ,c,hδ,hc,b⟩ := tangent_separation li reg
  exact ⟨δ,c,hδ,hc,b _⟩

structure Acceptance (ο : Type) [Fintype ο] [DecidableEq ο] (n m e : ℕ)
    (B : ℝ → Coordinates (2*e) → Space d) (x₀ : Coordinates (2*e)) (δ A D q : ℝ) where
  τ : ℝ
  radius : ℝ
  positive : 0 < τ
  narrow : 2*τ ≤ δ
  nonneg : 0 ≤ radius
  scale : m * radius^2 ≤ A^2 * (((n-m:ℕ):ℝ)+1)
  delay : q ≤ τ * (((n-m:ℕ):ℝ)+1)
  μ : Measure (Coordinates (2*e))
  ν : Measure ℝ
  parameterLaw : IsProbabilityMeasure μ
  timeLaw : IsProbabilityMeasure ν
  density : μ ≤ ENNReal.ofReal D • volume
  patch : ∀ᵐ x ∂μ, x ∈ closedBall x₀ δ
  window : ∀ᵐ t ∂ν, t ∈ Set.Icc τ (2*τ)
  outcomes : ℕ
  measurement : Fin outcomes → Matrix ο ο ℂ
  positiveEffect : ∀ j, 0 ≤ measurement j
  complete : ∑ j, measurement j = 1
  estimate : Fin outcomes → Space d
  event : Fin outcomes → Set (ℝ × Coordinates (2*e))
  measurable : ∀ j, MeasurableSet (event j)
  accuracy : ∀ j, ∀ z ∈ event j, dist (B z.1 z.2) (estimate j) ≤ radius

variable {B : ℝ → Coordinates (2*e) → Space d} {x₀ : Coordinates (2*e)}

def Acceptance.effect (S : Acceptance ο n m e B x₀ δ A D q) : Matrix ο ο ℂ :=
  ∑ j, (S.ν.prod S.μ).real (S.event j) • S.measurement j

def Acceptance.mass (S : Acceptance ο n m e B x₀ δ A D q) (c : ℝ) :=
  D * (4*S.radius/(c*S.τ))^(2*e)

theorem Acceptance.dominated (S : Acceptance ο n m e B x₀ δ A D q)
    (sep : SeparatedOn B x₀ δ c) (hc : 0 < c) (hD : 0 ≤ D) :
    S.effect ≤ S.mass c • (1 : Matrix ο ο ℂ) := by
  let _ := S.parameterLaw
  let _ := S.timeLaw
  rw [← S.complete, Finset.smul_sum]
  apply Finset.sum_le_sum
  intro j _
  exact smul_le_smul_of_nonneg_right
    (moving_measure sep hc S.positive S.narrow S.nonneg hD S.density S.patch S.window
      (S.event j) (S.measurable j) (S.estimate j) (S.accuracy j))
    (S.positiveEffect j)

structure Recorded (Φ : CPTPMap ι ο) (n m e : ℕ)
    (B : ℝ → Coordinates (2*e) → Space d) (x₀ : Coordinates (2*e)) (δ A D q : ℝ) where
  test : Acceptance ο n m e B x₀ δ A D q
  weight : Fin Φ.krausLen → ℝ
  nonneg : ∀ j, 0 ≤ weight j
  total : ∑ j, weight j = 1
  frame : (j : Fin Φ.krausLen) → Matrix ο (Fin (Φ.kraus j).rank) ℂ
  iso : ∀ j, (frame j)ᴴ * frame j = 1
  covers : ∀ j, frame j * (frame j)ᴴ * Φ.kraus j = Φ.kraus j
  success : 1/4 ≤ ∑ j, weight j * ((frame j)ᴴ * test.effect * frame j).trace.re

def Recorded.toProjected {Φ : CPTPMap ι ο} (S : Recorded Φ n m e B x₀ δ A D q)
    (sep : SeparatedOn B x₀ δ c) (hc : 0 < c) (hD : 0 ≤ D) (hq : 0 < q) :
    Projected Φ n m e (D * (4*A/(c*q))^(2*e)) where
  weight := S.weight
  nonneg := S.nonneg
  total := S.total
  frame := S.frame
  iso := S.iso
  covers := S.covers
  effect := S.test.effect
  mass := S.test.mass c
  mass_nonneg := mul_nonneg hD (by rw [pow_mul]; positivity)
  domination := S.test.dominated sep hc hD
  local_bound := scaling_bound hc S.test.positive hq (by positivity) hD S.test.scale S.test.delay
  success := S.success

theorem acceptance_input {X : Fin h → Space d} {aux : Bool}
    (sep : SeparatedOn B x₀ δ c) (hc : 0 < c) (hD : 0 ≤ D) (hq : 0 < q)
    (plain : ∀ Φ : CPTPMap (Word d n) (Word d m), (∀ i, Φ.apply (copies X n i) = copies X m i) →
      Nonempty (Recorded Φ n m e B x₀ δ A D q))
    (assisted : aux = true → ∀ k, ∀ C : Fin h → Space k, Admissible C →
      ∀ Φ : CPTPMap (Word d n × Fin k) (Word d m × Fin k),
      (∀ i, Φ.apply (copies X n i ⊗ₖ C i) = copies X m i ⊗ₖ C i) →
      Nonempty (Recorded Φ n m e B x₀ δ A D q)) :
    TestInput aux X n m e (D * (4*A/(c*q))^(2*e)) := by
  constructor
  · intro Φ hΦ
    exact ⟨(plain Φ hΦ).some.toProjected sep hc hD hq⟩
  intro ha k C ok Φ hΦ
  exact ⟨(assisted ha k C ok Φ hΦ).some.toProjected sep hc hD hq⟩

end LieMemory
