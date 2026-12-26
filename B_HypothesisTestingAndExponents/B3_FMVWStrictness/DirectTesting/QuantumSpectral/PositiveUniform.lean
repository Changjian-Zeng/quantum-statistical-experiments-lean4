import QuantumSpectral.PositiveRadius
import QuantumSpectral.UniformEffect

noncomputable section
namespace QuantumSpectral.Positive
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

open ZeroInterDuality Set MeasureTheory Filter Topology
open scoped Matrix.Norms.Frobenius

variable {S T : Set (Space m)}

def separateBest (S T : Set (Space m)) (n : ℕ) (r : ℝ) : ℝ :=
  sInf ((fun X => bestSuccess {X} T n r) '' S)

theorem separate_lower (hs : StateFamily S) (ht : PositiveFamily T) (n : ℕ) (r : ℝ) :
    bestSuccess S T n r ≤ separateBest S T n r := by
  apply le_csInf (hs.1.image _)
  rintro _ ⟨X,hx,rfl⟩
  exact best_restrict hs ht (hs.single hx) (singleton_subset_iff.mpr hx) (Subset.refl T) n le_rfl

theorem separate_upper (hs : StateFamily S) (ht : PositiveFamily T) (n : ℕ) (r : ℝ)
    {X : Space m} (hx : X ∈ S) : separateBest S T n r ≤ bestSuccess {X} T n r := by
  apply csInf_le _ (mem_image_of_mem (fun Z => bestSuccess {Z} T n r) hx)
  refine ⟨0,?_⟩
  rintro _ ⟨Y,hy,rfl⟩
  exact (best_bounds (hs.single hy) ht n r).1.le

theorem common_gap (hs : StateFamily S) (ht : PositiveFamily T) (n : ℕ) (r : ℝ) :
    bestSuccess S T n r ≤ separateBest S T n r ∧
    separateBest S T n r ≤ (Nat.multichoose (m^2) n : ℝ) * bestSuccess S T n r := by
  obtain ⟨f,hf,hi,h⟩ := uniform_effect ht.pos n r
  let D := (Nat.multichoose (m^2) n : ℝ)
  have e (X) (hx : X ∈ S) : separateBest S T n r ≤ D * f X := by
    obtain ⟨g,hg,lo,up⟩ := best_realized (hs.single hx) ht n r
    exact (separate_upper hs ht n r hx).trans
      ((lo X rfl).trans (h X (hs.2 X hx).1 g hg up))
  have hp := (best_bounds hs ht n r).1.trans_le (separate_lower hs ht n r)
  have hd : 0 < D := by
    obtain ⟨X,hx⟩ := hs.1
    by_contra! hz
    exact (hp.trans_le (e X hx)).not_ge (mul_nonpos_of_nonpos_of_nonneg hz
      (hf.nonneg (hs.2 X hx).1))
  refine ⟨separate_lower hs ht n r,(div_le_iff₀' hd).mp ?_⟩
  exact StrongFeasible.le_best ⟨f,hf,fun X hx => (div_le_iff₀' hd).mpr (e X hx),hi⟩ hs

theorem separate_limit (hs : StateFamily S) (ht : PositiveFamily T) (cs : IsCompact S)
    {r : ℕ → ℝ} {R : ℝ} (hr : Tendsto r atTop (𝓝 R)) :
    Tendsto (fun n : ℕ => -Real.log (separateBest S T n (r n)) / n) atTop
      (𝓝 (strongRate S T R)) := by
  obtain ⟨X,hx,e⟩ := hardest_single hs ht cs R
  have h := variable_rate (hs.single hx) ht hr
  rw [← e] at h
  have l (n : ℕ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
      -Real.log b / n ≤ -Real.log a / n :=
    div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log ha hab)) (Nat.cast_nonneg n)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h (variable_rate hs ht hr)
    (fun n => l n _ _ ((best_bounds hs ht n _).1.trans_le (separate_lower hs ht n _))
      (separate_upper hs ht n _ hx))
    (fun n => l n _ _ (best_bounds hs ht n _).1 (separate_lower hs ht n _))

end QuantumSpectral.Positive
