import RangeFrame
noncomputable section
namespace LieMemory
open MeasureTheory Matrix Metric BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.Frobenius

variable {d n m e k : ℕ} {A D q δ : ℝ}
  {ι ο α : Type} [Fintype ι] [Fintype ο] [DecidableEq ι] [DecidableEq ο]
  [Fintype α] [DecidableEq α] {B : ℝ → Coordinates (2*e) → Space d}
  {x₀ : Coordinates (2*e)}

structure SampleRegion (n m e : ℕ)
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
  measurable : StronglyMeasurable B.uncurry
  state : ∀ᵐ z ∂(ν.prod μ), IsQuantumState (B z.1 z.2)

structure ReadoutData (d k : ℕ) where
  N : Fin k → Space d
  positive : ∀ i, 0 ≤ N i
  complete : ∑ i, N i = 1
  F : (Fin k → ℝ) →L[ℝ] Space d
  recovers : ∀ ρ : Space d, ρ.IsHermitian → F (readout N ρ) = ρ

theorem choose_readout (d : ℕ) : ∃ k, Nonempty (ReadoutData d k) := by
  obtain ⟨k,N,hp,hc,F,hf⟩ := finite_decoder d
  exact ⟨k,⟨⟨N,hp,hc,F,hf⟩⟩⟩

structure WordMeasurement (k m : ℕ) (ο : Type) [Fintype ο] [DecidableEq ο] where
  M : Word k m → Matrix ο ο ℂ
  positive : ∀ w, 0 ≤ M w
  complete : ∑ w, M w = 1

def ReadoutData.single (N : ReadoutData d k) (m : ℕ) : WordMeasurement k m (Word d m) where
  M := wordEffect N.N
  positive := wordEffect_nonneg N.positive
  complete := wordEffect_sum N.complete

def ReadoutData.assisted (N : ReadoutData d k) (m : ℕ) (α : Type) [Fintype α] [DecidableEq α] :
    WordMeasurement k m (Word d m × α) where
  M w := wordEffect N.N w ⊗ₖ (1 : Matrix α α ℂ)
  positive := (wordEffect_with_identity N.positive N.complete).1
  complete := (wordEffect_with_identity N.positive N.complete).2

structure Motion (Φ : CPTPMap ι ο) (e : ℕ) where
  R : Matrix ι ι ℂ
  state : IsQuantumState R
  U : Sample e → Matrix ο ο ℂ
  unit : ∀ z, (U z)ᴴ * U z = 1
  measurable : StronglyMeasurable U

variable (J : SampleRegion n m e B x₀ δ A D q) (N : ReadoutData d k)
    (M : WordMeasurement k m ο) {Φ : CPTPMap ι ο} (L : Motion Φ e)

def SampleRegion.accept (J : SampleRegion n m e B x₀ δ A D q) (N : ReadoutData d k)
    (M : WordMeasurement k m ο) : Acceptance ο n m e B x₀ δ A D q where
  τ := J.τ
  radius := J.radius
  positive := J.positive
  narrow := J.narrow
  nonneg := J.nonneg
  scale := J.scale
  delay := J.delay
  μ := J.μ
  ν := J.ν
  parameterLaw := J.parameterLaw
  timeLaw := J.timeLaw
  density := J.density
  patch := J.patch
  window := J.window
  outcomes := Fintype.card (Word k m)
  measurement i := M.M ((Fintype.equivFin (Word k m)).symm i)
  positiveEffect _ := M.positive _
  complete := (Equiv.sum_comp (Fintype.equivFin (Word k m)).symm M.M).trans M.complete
  estimate i := N.F (histogram ((Fintype.equivFin (Word k m)).symm i))
  event i := {z | dist (B z.1 z.2) (N.F (histogram ((Fintype.equivFin (Word k m)).symm i)))
    ≤ J.radius}
  measurable i := by
    have h : Continuous (fun X : Space d =>
        dist X (N.F (histogram ((Fintype.equivFin (Word k m)).symm i)))) :=
      continuous_id.dist continuous_const
    exact measurableSet_le (h.comp_stronglyMeasurable J.measurable).measurable measurable_const
  accuracy _ _ h := h

def SampleRegion.rotate (J : SampleRegion n m e B x₀ δ A D q) (N : ReadoutData d k)
    (M : WordMeasurement k m ο) (L : Motion Φ e) : Rotation Φ n m e B x₀ δ A D q where
  test := J.accept N M
  R := L.R
  state := L.state
  U := L.U
  unit := L.unit
  frame i := imageFrame (Φ.kraus i)
  iso _ := imageFrame_iso _
  covers _ := imageFrame_covers _

def SampleRegion.recover : Reconstruction (J.rotate N M L) where
  k := k
  code := Fintype.equivFin (Word k m)
  N := N.N
  positive := N.positive
  total := N.complete
  F := N.F
  recovers := N.recovers
  estimate w := congrArg (fun v => N.F (histogram v)) ((Fintype.equivFin (Word k m)).symm_apply_apply w)
  event _ _ h := h
  state := J.state

theorem SampleRegion.labels (w : Word k m) :
    (J.rotate N M L).test.measurement ((J.recover N M L).code w) = M.M w :=
  congrArg M.M ((Fintype.equivFin (Word k m)).symm_apply_apply w)

end LieMemory
