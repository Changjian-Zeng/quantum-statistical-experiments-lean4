import QuantumSpectral.UnifiedTesting
import QuantumSpectral.SharedState

/-! Critical endpoint checks for compact families with a common normalized state. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder

variable {m : ℕ} {S R : Set (Space m)}

private theorem critical_scale (d : ℝ) (n : ℕ) :
    Real.exp (d/2)^(2*n) = scale d n := by
  rw [pow_mul,pow_two,← Real.exp_add,add_halves,scale,Real.exp_nat_mul]

theorem shared_power_loss (ks : IsCompact S) (kr : IsCompact R)
    (hs : ∀ X ∈ S, X.PosDef) (hr : ∀ Y ∈ R, Y.PosDef)
    (trS : ∀ X ∈ S, X.trace = 1) (trR : ∀ Y ∈ R, Y.trace = 1)
    (common : ∃ Z, Z ∈ S ∧ Z ∈ R) (d r : ℝ) (n : ℕ) :
    blockLoss S R d r n = pathRadius S R d r ^ (2*n) := by
  obtain ⟨Z,hz,hw⟩ := common
  have ns : S.Nonempty := ⟨Z,hz⟩
  have nr : R.Nonempty := ⟨Z,hw⟩
  rw [shared_loss ks kr ns nr hs hr trS trR ⟨Z,hz,hw⟩,
    shared_radius ks kr ns nr hs hr trS trR ⟨Z,hz,hw⟩,
    ← critical_scale d n, ← critical_scale r n]
  rcases le_total (Real.exp (d/2)) (Real.exp (r/2)) with h|h
  · rw [min_eq_left h,min_eq_left (pow_le_pow_left₀ (Real.exp_pos _).le h _)]
  · rw [min_eq_right h,min_eq_right (pow_le_pow_left₀ (Real.exp_pos _).le h _)]

variable {I J : Type} [Nonempty I] [Nonempty J]
  {X : I → Space m} {Y : J → Space m}
  (kx : IsCompact (range X)) (ky : IsCompact (range Y))
  (hx : ∀ i, (X i).PosDef) (hy : ∀ j, (Y j).PosDef)
  (tx : ∀ i, (X i).trace = 1) (ty : ∀ j, (Y j).trace = 1)
  (common : ∃ i j, X i = Y j)

include kx ky hx hy tx ty common

private theorem shared_range_radius (d r : ℝ) :
    pathRadius (range X) (range Y) d r = min (Real.exp (d/2)) (Real.exp (r/2)) := by
  refine shared_radius kx ky (range_nonempty X) (range_nonempty Y)
    (forall_mem_range.mpr hx) (forall_mem_range.mpr hy)
    (forall_mem_range.mpr tx) (forall_mem_range.mpr ty) ?_ d r
  obtain ⟨i,j,e⟩ := common
  exact ⟨X i,mem_range_self i,⟨j,e.symm⟩⟩

theorem shared_strict_cut (o : Bool) (d r : ℝ) :
    (d:EReal) < compactRate X Y o r ↔ d < 0 ∨ r < 0 := by
  rw [(full_testing kx ky hx hy d r).2.2.2.2.2.1 o,
    shared_range_radius kx ky hx hy tx ty common, min_lt_iff,
    Real.exp_lt_one_iff,Real.exp_lt_one_iff]
  exact or_congr (by constructor <;> intro h <;> linarith)
    (by constructor <;> intro h <;> linarith)

theorem shared_operational_rate (o : Bool) (r : ℝ) :
    compactRate X Y o r = if r < 0 then ⊤ else 0 := by
  refine cuts_equal fun d => ?_
  rw [shared_strict_cut kx ky hx hy tx ty common]
  by_cases hr : r < 0
  · simp [hr]
  · simp [hr]

theorem shared_critical :
    pathRadius (range X) (range Y) 0 0 = 1 ∧
    (∀ o, compactRate X Y o 0 = 0) ∧
    (∀ o, ¬ possible (repeated X) (repeated Y) o 0 0) ∧
    ¬ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ gapAt (range X) (range Y) 0 0 t := by
  have rate (o : Bool) : compactRate X Y o 0 = 0 := by
    simp [shared_operational_rate kx ky hx hy tx ty common o 0]
  refine ⟨?_,rate,?_,?_⟩
  · simp [shared_range_radius kx ky hx hy tx ty common 0 0]
  · intro o
    rw [← compact_lt kx ky o 0 0,rate]
    simp
  · rw [← (full_testing kx ky hx hy 0 0).2.2.2.2.2.2 false,rate]
    simp

end QuantumSpectral

#print axioms QuantumSpectral.shared_power_loss
#print axioms QuantumSpectral.shared_strict_cut
#print axioms QuantumSpectral.shared_operational_rate
#print axioms QuantumSpectral.shared_critical
