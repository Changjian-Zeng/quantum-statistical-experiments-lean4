import QuantumSpectral.SliceInfimum
import QuantumSpectral.SliceLowerRoot
import QuantumSpectral.SliceScale
import QuantumSpectral.SliceFrequentPSD
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder Topology Matrix.Norms.Frobenius
variable {m : ℕ} {S R : Set (Space m)} {d r t c : ℝ}

variable {I J : Type} [Nonempty I] [Nonempty J]
  {X : I → Space m} {Y : J → Space m}
  (kx : IsCompact (range X)) (ky : IsCompact (range Y))
  (hx : ∀ i, (X i).PosSemidef) (hy : ∀ j, (Y j).PosSemidef)

include kx ky hx hy


theorem operational_roots_psd (d r : ℝ) :
    let u := fun n : ℕ => (blockLoss (range X) (range Y) d r n)^(1/(n:ℝ))
    ((d:EReal) < compactRate X Y false r ↔ limsup u atTop < 1) ∧
    ((d:EReal) < compactRate X Y true r ↔ liminf u atTop < 1) := by
  have a := limsup_iff_lossBound_psd kx ky (range_nonempty X) (range_nonempty Y)
    (forall_mem_range.mpr hx) (forall_mem_range.mpr hy) d r zero_lt_one
  have b := liminf_iff_frequent_psd kx ky (range_nonempty X) (range_nonempty Y)
    (forall_mem_range.mpr hx) (forall_mem_range.mpr hy) d r zero_lt_one
  rw [one_pow] at a b
  exact ⟨(direct_loss_psd kx ky hx hy d r).trans a.symm,
    (frequent_loss_psd kx ky hx hy d r).trans b.symm⟩

theorem shift_cut_convergence (d r : ℝ) :
    (∃ v : ℝ, Tendsto (fun n : ℕ => (blockLoss (range X) (range Y) d r n)^(1/(n:ℝ)))
      atTop (𝓝 v)) ↔
    ∀ c : ℝ, 0 < c →
      let a := -(2 * Real.log c)
      ((↑(d+a) : EReal) < compactRate X Y true (r+a) ↔
       (↑(d+a) : EReal) < compactRate X Y false (r+a)) := by
  rw [root_converges_iff_psd kx ky (range_nonempty X) (range_nonempty Y)
    (forall_mem_range.mpr hx) (forall_mem_range.mpr hy) d r]
  refine forall_congr' fun c => forall_congr' fun hc => ?_
  dsimp only
  rw [frequent_loss_psd kx ky hx hy,direct_loss_psd kx ky hx hy]
  exact iff_congr (scale_frequent_psd kx ky (range_nonempty X) (range_nonempty Y)
    (forall_mem_range.mpr hx) (forall_mem_range.mpr hy) d r hc)
    (scale_lossBound_psd kx ky (range_nonempty X) (range_nonempty Y)
    (forall_mem_range.mpr hx) (forall_mem_range.mpr hy) d r hc)

theorem all_rates_iff_all_roots :
    (∀ r : ℝ, compactRate X Y false r = compactRate X Y true r) ↔
    ∀ d r : ℝ, ∃ v : ℝ, Tendsto (fun n : ℕ =>
      (blockLoss (range X) (range Y) d r n)^(1/(n:ℝ))) atTop (𝓝 v) := by
  constructor
  · intro eq d r
    apply (shift_cut_convergence kx ky hx hy d r).mpr
    intro c _
    dsimp only
    rw [eq]
  intro h r
  apply cuts_equal
  intro d
  have g := (shift_cut_convergence kx ky hx hy d r).mp (h d r) 1 one_pos
  simpa using g.symm

end QuantumSpectral

#print axioms QuantumSpectral.operational_roots_psd
#print axioms QuantumSpectral.shift_cut_convergence
#print axioms QuantumSpectral.all_rates_iff_all_roots
