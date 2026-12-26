import JointColumns
import CommonFrame

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real Filter
open scoped MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [LinearOrder I] {d n m : ℕ}
  {X : I → Mat (Fin d)} {T A : I → Mat (Fin m)} {F : WordFold d n}
  {C K g ε t r η : ℝ} {w : I → ℝ}

abbrev jointRow (D : JointTable X A T t r) (i : I) :=
  fun j => (D i j).U

theorem joint_cross (hf : ∀ i, IsFaithfulState (X i))
    (cov : CoversIntersections F) (joint : JointRetained hf F C g ε)
    (hw : prior w) (hη : 0 ≤ η) (he : η ≤ ε) :
    let Y := fun i => w i • foldedRows F X i
    let T := retainedProjector (folded_states F (fun i => (hf i).isQuantumState))
      w (exp (-(C+η)*(n:ℝ)))
    ∀ D : JointTable X Y T t r, ∀ i, (blockCross (jointRow D i))^2 ≤
      (Fintype.card I:ℝ)^4 * ((F.size:ℝ) * exp (-g*n)) := by
  intro Y T D i
  let f := fun p : I × I => if p.1 = p.2 then (0:ℝ) else
    (frameBlock (jointRow D i) p.1 * frameBlock (jointRow D i) p.2).trace.re
  have b (j : I) : frameBlock (jointRow D i) j = jointBlock X T i j := (D i j).proj
  have a (p : I × I) : f p ^ 2 ≤ (F.size:ℝ) * exp (-g*n) := by
    obtain ⟨j,k⟩ := p
    change (if j = k then (0:ℝ) else
      (frameBlock (jointRow D i) j * frameBlock (jointRow D i) k).trace.re)^2 ≤ _
    split
    · simp only [zero_pow (by decide : 2 ≠ 0)]; positivity
    next jk =>
      rw [b,b]
      unfold jointBlock
      split
      next ij =>
        split
        next ik =>
          have e : T i * T k = T k * T i :=
            (cov I X (fun a => (hf a).isQuantumState) w (exp (-(C+η)*(n:ℝ))) i k ik.2).2.1.eq
          rw [e]
          exact (joint w hw η hη he).2.2.2 i j k i ij.1 ik.1 jk ij.2 ik.2.symm
        simp only [Matrix.mul_zero,trace_zero,Complex.zero_re,zero_pow (by decide : 2 ≠ 0)]
        positivity
      simp only [Matrix.zero_mul,trace_zero,Complex.zero_re,zero_pow (by decide : 2 ≠ 0)]
      positivity
  have bnd := sum_fourth f a
  rw [Fintype.card_prod,Nat.cast_mul,← sq,← pow_mul,Fintype.sum_prod_type] at bnd
  exact bnd

end MultipleDecisions
