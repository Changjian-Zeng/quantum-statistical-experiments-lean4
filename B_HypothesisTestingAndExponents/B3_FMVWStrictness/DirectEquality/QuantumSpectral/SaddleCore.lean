import QuantumSpectral.Pieces
import Mathlib.Topology.Sion

/-! Simultaneous bounds on compact convex domains and the binary risk saddle. -/
namespace QuantumSpectral
open Matrix Set

section General

variable {E F : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    {X : Set E} {Y : Set F}

theorem saddle_on (f : E → F → ℝ)
    (nx : X.Nonempty) (cx : Convex ℝ X) (kx : IsCompact X)
    (ny : Y.Nonempty) (cy : Convex ℝ Y) (ky : IsCompact Y)
    (left : ∀ y ∈ Y, ContinuousOn (fun x => f x y) X ∧ ConvexOn ℝ X (fun x => f x y))
    (right : ∀ x ∈ X, ContinuousOn (f x) Y ∧ ConcaveOn ℝ Y (f x)) :
    ∃ a ∈ X, ∃ b ∈ Y, IsSaddlePointOn X Y f a b :=
  Sion.exists_isSaddlePointOn (f := f) nx cx kx
    (fun y hy => (left y hy).1.lowerSemicontinuousOn)
    (fun y hy => (left y hy).2.quasiconvexOn) cy ny ky
    (fun x hx => (right x hx).1.upperSemicontinuousOn)
    (fun x hx => (right x hx).2.quasiconcaveOn)

theorem uniform_choice (f : E → F → ℝ)
    (nx : X.Nonempty) (cx : Convex ℝ X) (kx : IsCompact X)
    (ny : Y.Nonempty) (cy : Convex ℝ Y) (ky : IsCompact Y)
    (left : ∀ y ∈ Y, ContinuousOn (fun x => f x y) X ∧ ConvexOn ℝ X (fun x => f x y))
    (right : ∀ x ∈ X, ContinuousOn (f x) Y ∧ ConcaveOn ℝ Y (f x))
    (c : ℝ) (each : ∀ y ∈ Y, ∃ x ∈ X, f x y ≤ c) :
    ∃ x ∈ X, ∀ y ∈ Y, f x y ≤ c := by
  obtain ⟨a,ha,b,hb,s⟩ := saddle_on f nx cx kx ny cy ky left right
  obtain ⟨x,hx,h⟩ := each b hb
  exact ⟨a,ha,fun y hy => (s x hx y hy).trans h⟩

end General

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem risk_left (W : Set (Mat ι)) (cw : Convex ℝ W) (A B : Mat ι) :
    ContinuousOn (risk A B) W ∧ ConvexOn ℝ W (risk A B) := by
  refine ⟨Continuous.continuousOn ?_,cw,?_⟩
  · unfold risk
    fun_prop
  · intro S _ T _ a b _ _ h
    have eq : 1 - (a • S + b • T) = a • (1-S) + b • (1-T) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, h, one_smul]
    apply le_of_eq
    simp only [risk, eq, Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul,
      Complex.add_re, Complex.smul_re, smul_eq_mul]
    ring

private theorem risk_right (W : Set (Mat ι × Mat ι)) (cw : Convex ℝ W) (T : Mat ι) :
    ContinuousOn (fun p => risk p.1 p.2 T) W ∧
    ConcaveOn ℝ W (fun p => risk p.1 p.2 T) := by
  refine ⟨Continuous.continuousOn ?_,cw,?_⟩
  · unfold risk
    fun_prop
  · intro p _ q _ a b _ _ _
    apply le_of_eq
    simp only [risk, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul,
      Complex.add_re, Complex.smul_re, smul_eq_mul]
    ring

set_option maxHeartbeats 600000 in
theorem risk_saddle_on (W : Set (Mat ι)) (D : Set (Mat ι × Mat ι))
    (nw : W.Nonempty) (cw : Convex ℝ W) (kw : IsCompact W)
    (nd : D.Nonempty) (cd : Convex ℝ D) (kd : IsCompact D) :
    ∃ T ∈ W, ∃ p ∈ D, (∀ q ∈ D, risk q.1 q.2 T ≤ risk p.1 p.2 T) ∧
      (∀ S ∈ W, risk p.1 p.2 T ≤ risk p.1 p.2 S) := by
  let f := fun (T : Mat ι) (p : Mat ι × Mat ι) => risk p.1 p.2 T
  obtain ⟨T,ht,p,hp,s⟩ := saddle_on (X := W) (Y := D) f nw cw kw nd cd kd
    (fun p _ => risk_left W cw p.1 p.2) (fun T _ => risk_right D cd T)
  exact ⟨T,ht,p,hp,s T ht,fun S hs => s S hs p hp⟩

end QuantumSpectral
