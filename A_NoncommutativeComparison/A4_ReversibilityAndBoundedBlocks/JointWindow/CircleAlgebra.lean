import TraceFamily
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

noncomputable section
namespace LieMemory
open Matrix MeasureTheory AddCircle Filter
open scoped Matrix.Norms.L2Operator ENNReal
variable {d : ℕ} {a b : ℝ} {W F G H : BoundaryCircle → Space d}

def RegularField (F : BoundaryCircle → Space d) : Prop :=
  CircleAnalytic F ∧ ∀ i j, ∃ b : ℝ, ∀ᵐ t ∂circleLaw, ‖F t i j‖ ≤ b

theorem RegularField.boundary (hf : RegularField F) : BoundaryRegular F :=
  fun i j => ⟨hf.1.1 i j, hf.2 i j, hf.1.2 i j⟩

theorem RegularField.memLp (hf : RegularField F) : MemLp F ∞ circleLaw := by
  let M : (Fin d → Fin d → ℂ) →L[ℂ] Space d :=
    (Matrix.ofLinearEquiv ℂ).toLinearMap.toContinuousLinearMap
  have h : MemLp (fun t => fun i j => F t i j) ∞ circleLaw := by
    refine memLp_pi_iff.mpr fun i => memLp_pi_iff.mpr fun j => ?_
    obtain ⟨C, hc⟩ := hf.2 i j
    exact MemLp.of_bound (hf.1.1 i j).aestronglyMeasurable C hc
  exact h.continuousLinearMap_comp M

theorem RegularField.of_memLp (hf : MemLp F ∞ circleLaw)
    (hh : ∀ i j, ∀ n : ℤ, 0 < n → (∫ t, fourier n t * F t i j ∂circleLaw) = 0) :
    RegularField F := by
  have he (i j : Fin d) : MemLp (fun t => F t i j) ∞ circleLaw :=
    hf.continuousLinearMap_comp (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  exact ⟨⟨fun i j => (he i j).integrable le_top, hh⟩,
    fun i j => ⟨_,ae_le_lpNorm_exponent_top (he i j)⟩⟩

theorem RegularField.const (X : Space d) : RegularField (fun _ => X) := by
  refine ⟨⟨fun _ _ => integrable_const _, ?_⟩, fun i j => ⟨‖X i j‖, ae_of_all _ fun _ => le_rfl⟩⟩
  intro i j n hn
  have ho : (∫ t, fourier n t ∂circleLaw) = 0 :=
    integral_eq_zero_of_add_right_eq_neg (fourier_add_half_inv_index hn.ne' zero_lt_one)
  rw [integral_mul_const, ho, zero_mul]

theorem RegularField.mul (hf : RegularField F) (hg : RegularField G) :
    RegularField (fun t => F t * G t) := by
  have h : MemLp (F * G) ∞ circleLaw := hf.memLp.mul hg.memLp
  exact RegularField.of_memLp h fun i j => (boundary_product_tests hf.boundary hg.boundary i j).2

theorem RegularField.moment (hf : RegularField F) (n : ℤ) (hn : 0 < n) :
    (∫ t, fourier n t • F t ∂circleLaw) = 0 := by
  apply Matrix.ext
  intro i j
  let e : Space d →L[ℂ] ℂ := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  exact (e.integral_comp_comm ((hf.memLp.integrable le_top).fourier_smul n)).symm.trans
    (hf.1.2 i j n hn)

theorem RegularField.linear (hf : RegularField F) (Q : Space d →ₗ[ℂ] Space d) :
    RegularField (fun t => Q (F t)) := by
  apply RegularField.of_memLp (hf.memLp.continuousLinearMap_comp Q.toContinuousLinearMap)
  intro i j n hn
  let e : Space d →L[ℂ] ℂ :=
    (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.comp Q.toContinuousLinearMap
  have h := e.integral_comp_comm ((hf.memLp.integrable le_top).fourier_smul n)
  simp only [map_smul, hf.moment n hn, map_zero] at h
  exact h

theorem RegularField.center_const (X : Space d) :
    diskMatrix (fun _ => X) 0 = X :=
  Matrix.ext fun i j => diskSeries_constant (X i j) _

theorem RegularField.center_integral (hf : RegularField F) :
    diskMatrix F 0 = ∫ t, F t ∂circleLaw := by
  apply Matrix.ext
  intro i j
  let e : Space d →L[ℂ] ℂ := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  rw [diskMatrix,Matrix.of_apply,diskSeries_zero]
  exact e.integral_comp_comm (hf.memLp.integrable le_top)

theorem RegularField.center_linear (hf : RegularField F) (Q : Space d →ₗ[ℂ] Space d) :
    diskMatrix (fun t => Q (F t)) 0 = Q (diskMatrix F 0) := by
  rw [(hf.linear Q).center_integral, hf.center_integral]
  exact Q.toContinuousLinearMap.integral_comp_comm (hf.memLp.integrable le_top)

theorem RegularField.center_mul (hf : RegularField F) (hg : RegularField G) :
    diskMatrix (fun t => F t * G t) 0 = diskMatrix F 0 * diskMatrix G 0 := by
  apply Matrix.ext
  intro i j
  let a (k : Fin d) (t : BoundaryCircle) := F t i k * G t k j
  have h (k : Fin d) : Integrable (a k) circleLaw ∧
      diskSeries (a k) 0 = diskMatrix F 0 i k * diskMatrix G 0 k j := by
    obtain ⟨u,⟨_,p⟩,m⟩ := hf.boundary i k
    obtain ⟨v,⟨_,q⟩,n⟩ := hg.boundary k j
    have c := conv_product u v p q m n
    exact ⟨c.1,c.2.2.2 0 (by simp)⟩
  rw [diskMatrix,Matrix.of_apply,diskSeries_zero,Matrix.mul_apply]
  change (∫ t, ∑ k, a k t ∂circleLaw) = _
  rw [integral_finsetSum _ (fun k _ => (h k).1)]
  apply Finset.sum_congr rfl
  intro k _
  exact (diskSeries_zero (a k)).symm.trans (h k).2

theorem RegularField.hermitian (hf : RegularField F)
    (hh : ∀ᵐ t ∂circleLaw, (F t).IsHermitian) :
    ∀ᵐ t ∂circleLaw, F t = diskMatrix F 0 := by
  simp only [diskMatrix,diskSeries_zero]
  exact hermitian_fourier_constant hf.1.1 hh hf.1.2

theorem StripPair.regular_forward (h : StripPair W G H a b) : RegularField G :=
  ⟨⟨fun i j => h.transposed.forward.1 j i, fun i j => h.transposed.forward.2 j i⟩,
    fun i j => ⟨_,h.transposed.bounded j i⟩⟩

theorem StripPair.regular_backward (h : StripPair W G H a b) : RegularField H :=
  ⟨⟨fun i j => h.transposed.backward.1 j i, fun i j => h.transposed.backward.2 j i⟩,
    fun i j => ⟨_,h.transposed.inverseBound j i⟩⟩

theorem StripPair.conjugated_constant (h : StripPair W G H a b)
    (Q : Space d →ₗ[ℂ] Space d) (Y : Space d)
    (hh : ∀ᵐ t ∂circleLaw, (H t * Q (G t * Y * H t) * G t).IsHermitian) :
    ∀ᵐ t ∂circleLaw, H t * Q (G t * Y * H t) * G t = Q Y := by
  have g := h.regular_forward
  have k := h.regular_backward
  have c := RegularField.const Y
  have q := (g.mul c).mul k
  have e := ((k.mul (q.linear Q)).mul g).hermitian hh
  have ho := h.origin
  rw [stripMatrix,stripMatrix,stripCoordinate_zero] at ho
  rw [(k.mul (q.linear Q)).center_mul g, k.center_mul (q.linear Q), q.center_linear Q,
    (g.mul c).center_mul k, g.center_mul c, RegularField.center_const, ho.1, ho.2,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one] at e
  exact e

end LieMemory
