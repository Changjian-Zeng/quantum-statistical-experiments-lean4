import NormalizedSolve

noncomputable section
namespace LieMemory
open Matrix MeasureTheory AddCircle
open scoped InnerProductSpace Matrix.Norms.L2Operator

variable {d : ℕ} {a b : ℝ} {W G H : BoundaryCircle → Space d}
  {x : BoundarySpace (Fiber d)}

theorem StripPair.strict_first (h : StripPair W G H a b)
    (hx : x ∈ strictModes (Fiber d)) (j : Fin d) :
    (∫ t, fourier (-1) t * (onFiber (G t)ᵀ (x t)) j ∂circleLaw) =
      ⟪circleBase (Fiber d) (unitColumn j),boundaryShift (-1) x⟫_ℂ := by
  have hg (i : Fin d) : MemLp (fun t => G t i j) 2 circleLaw :=
    MemLp.of_bound (h.transposed.forward.1 j i).aestronglyMeasurable _
      (h.transposed.bounded j i)
  have hi (i : Fin d) :
      Integrable (fun t => fourier (-1) t * (G t i j * x t i)) circleLaw :=
    ((hg i).integrable_mul (normalized_component x i)).fourier_smul (-1)
  have mean (i : Fin d) : (∫ t, G t i j ∂circleLaw) = (1 : Space d) i j := by
    have h₀ := h.origin.1
    rw [stripMatrix,stripCoordinate_zero] at h₀
    have v := congrArg (fun M : Space d => M i j) h₀
    simpa only [diskMatrix,Matrix.of_apply,diskSeries_zero] using v
  have eq (i : Fin d) :
      (∫ t, fourier (-1) t * (G t i j * x t i) ∂circleLaw) =
        (1 : Space d) i j * ∫ t, fourier (-1) t * x t i ∂circleLaw := by
    have c := conv_coeff (hg i) (normalized_component x i)
      (h.transposed.forward.2 j i) (fun n hn => normalized_strict hx i n hn.le) 1
    have h₀ := normalized_strict hx i 0 le_rfl
    simp only [fourier_zero,one_mul] at h₀
    rw [Finset.sum_range_succ,Finset.range_one,Finset.sum_singleton] at c
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.sub_zero,Nat.sub_self,fourierCoeff,neg_zero,
      fourier_zero,smul_eq_mul,one_mul,h₀,mul_zero,add_zero,mean i] using c
  have entry (t : BoundaryCircle) :
      (onFiber (G t)ᵀ (x t)) j = ∑ i, G t i j * x t i := rfl
  simp_rw [entry,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hi i),normalized_mode]
  simp_rw [eq]
  simp [Matrix.one_apply]

end LieMemory
