import SpectralReturn.FidelTails

noncomputable section
namespace SpectralReturn
open Real Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000
variable {I : Type} [Fintype I] [DecidableEq I]

namespace Entries

theorem quadratic (z w : ℂ) (t : ℝ) :
    2*t*(z*star w).re ≤ ‖z‖^2 + t^2*‖w‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.star_def,Complex.mul_re,
    Complex.conj_re,Complex.conj_im]
  linarith only [sq_nonneg (z.re-t*w.re),sq_nonneg (z.im-t*w.im)]

theorem weighted {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (z w : ℂ) (t : ℝ) :
    2*t*(√x*√y*(z*star w).re) ≤
    √x*√y*‖z‖^2 + (t^2/2)*((x+y)*‖w‖^2) := by
  have am : √x*√y ≤ (x+y)/2 := by
    linarith only [sq_sqrt hx,sq_sqrt hy,sq_nonneg (√x-√y)]
  have h₁ := mul_le_mul_of_nonneg_left (quadratic z w t)
    (mul_nonneg (sqrt_nonneg x) (sqrt_nonneg y))
  have h₂ := mul_le_mul_of_nonneg_right am (mul_nonneg (sq_nonneg t) (sq_nonneg ‖w‖))
  linarith only [h₁,h₂]

theorem polar (a b : Spec I) :
    ∃ V : Matrix I I ℂ, Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      (CFC.sqrt a.op * CFC.sqrt b.op * V).trace.re = rootFidelity a.op b.op := by
  have h (X : Matrix I I ℂ) : (CFC.sqrt X)ᴴ = CFC.sqrt X :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
  obtain ⟨V,hV,eq⟩ := exists_unitary_polar_decomp (CFC.sqrt b.op * CFC.sqrt a.op)
  have v : Vᴴ * V = 1 := hV.1
  refine ⟨V,v,hV.2,?_⟩
  rw [conjTranspose_mul,h,h,← Matrix.mul_assoc,Matrix.mul_assoc (CFC.sqrt a.op),
    CFC.sqrt_mul_sqrt_self b.op b.positive.nonneg] at eq
  have adj := congrArg Matrix.conjTranspose eq
  rw [conjTranspose_mul,h,h,conjTranspose_mul,h] at adj
  rw [adj,Matrix.mul_assoc,v,Matrix.mul_one,rootFidelity]

end Entries

theorem root_le (a b : Spec I) (ha : IsQuantumState a.op) (hb : IsQuantumState b.op) :
    (rootFidelity a.op b.op)^2 ≤ mass a b := by
  obtain ⟨V,hl,hr,eq⟩ := Entries.polar a b
  let W := a.Uᴴ * Vᴴ * b.U
  have wl : Wᴴ * W = 1 := by
    simp only [W,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc a.U,a.right,Matrix.one_mul,← Matrix.mul_assoc V,hr,Matrix.one_mul,
      b.left]
  have wr : W * Wᴴ = 1 := by
    simp only [W,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc b.U,b.right,Matrix.one_mul,← Matrix.mul_assoc Vᴴ,hl,Matrix.one_mul,
      a.left]
  have adj : b.Uᴴ * V * a.U = Wᴴ := by
    simp only [W,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  let t := rootFidelity a.op b.op
  have le : 2*t*(CFC.sqrt a.op * CFC.sqrt b.op * V).trace.re ≤
      mass a b + (t^2/2) * (∑ i, ∑ j, (a.val i+b.val j) * ‖W i j‖^2) := by
    rw [weighted_trace,adj]
    simp only [mass,wt,conjTranspose_apply,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    exact Entries.weighted (a.nn i) (b.nn j) ((a.Uᴴ * b.U) i j) (W i j) t
  rw [Entries.total a b ha hb wl wr,eq] at le
  dsimp [t] at le
  linarith only [le]

end SpectralReturn
