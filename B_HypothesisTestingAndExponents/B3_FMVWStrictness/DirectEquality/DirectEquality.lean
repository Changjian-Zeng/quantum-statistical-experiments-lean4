import DirectRadius
import DirectAttainment
import DirectTesting

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder

variable {m : ℕ} {X Y : Fin 2 → Space m}

theorem semidefinite_testing_family
    (hx : ∀ i, (X i).PosSemidef) (tx : ∀ i, (X i).trace = 1) :
    StateFamily {X 0,X 1} := by
  refine ⟨insert_nonempty _ _,fun Z hz => ?_⟩
  simp only [mem_insert_iff,mem_singleton_iff] at hz
  rcases hz with rfl | rfl
  · exact ⟨hx 0,tx 0⟩
  · exact ⟨hx 1,tx 1⟩

variable (hx : ∀ i, (X i).PosSemidef) (hy : ∀ i, (Y i).PosSemidef)
include hx hy

/-- Equality in the direct bound (X.168) is characterized by strict cuts of
the single-copy path radius. The infimum of the means may be infinite. -/
theorem x168_semidefinite_radius (o : Bool) (r : ℝ) :
    direct (repeated X) (repeated Y) o r = geometricBound X Y r ↔
      ∀ d : ℝ, (d : EReal) < geometricBound X Y r →
        pathRadius (range X) (range Y) d r < 1 := by
  refine ⟨fun e d hd => (semidefinite_path_cut hx hy o d r).mp (hd.trans_eq e.symm),
    fun h => le_antisymm (geometricBound_upper hx hy o r) ?_⟩
  exact cut_le fun d hd => (semidefinite_path_cut hx hy o d r).mpr (h d hd)

/-- Real thresholds below the bound, with zero Petz overlaps permitted. -/
theorem x168_semidefinite_cut (d r : ℝ) :
    (d : EReal) < geometricBound X Y r ↔
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ∃ a ∈ Ioo (0:ℝ) 1,
        (matPosRpow (geometricArc X s) a *
          matPosRpow (geometricArc Y t) (1-a)).trace.re < Real.exp (-a*d-(1-a)*r) := by
  rw [geometricBound_cut hx hy]
  refine forall_congr' fun s => forall_congr' fun _ => forall_congr' fun t =>
    forall_congr' fun _ => exists_congr fun a => and_congr_right fun _ => ?_
  rw [show -a*d-(1-a)*r = -(a*d+(1-a)*r) by ring,Real.exp_neg,← one_div,
    lt_div_iff₀' (Real.exp_pos _)]

/-- The witness uses a rational d and the original open order interval.
The right side refers only to single-copy data. -/
theorem x168_semidefinite_strict (o : Bool) (r : ℝ) :
    direct (repeated X) (repeated Y) o r < geometricBound X Y r ↔
      ∃ d : ℚ, 1 ≤ pathRadius (range X) (range Y) d r ∧
        ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ∃ a ∈ Ioo (0:ℝ) 1,
          (matPosRpow (geometricArc X s) a *
            matPosRpow (geometricArc Y t) (1-a)).trace.re < Real.exp (-a*(d:ℝ)-(1-a)*r) := by
  rw [semidefinite_strict_cut hx hy]
  exact exists_congr fun d => and_congr_right fun _ => x168_semidefinite_cut hx hy d r

/-- A single-copy equality criterion with no logarithms or extended-real
comparisons on the right. -/
theorem x168_semidefinite_iff (o : Bool) (r : ℝ) :
    direct (repeated X) (repeated Y) o r = geometricBound X Y r ↔
      ∀ d : ℚ, 1 ≤ pathRadius (range X) (range Y) d r →
        ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1, ∀ a ∈ Ioo (0:ℝ) 1,
          Real.exp (-a*(d:ℝ)-(1-a)*r) ≤ (matPosRpow (geometricArc X s) a *
            matPosRpow (geometricArc Y t) (1-a)).trace.re := by
  rw [← (geometricBound_upper hx hy o r).not_lt_iff_eq,
    x168_semidefinite_strict hx hy]
  push Not
  rfl

/-- The two original bounds for the same four density matrices. -/
theorem semidefinite_testing_bounds
    (tx : ∀ i, (X i).trace = 1) (ty : ∀ i, (Y i).trace = 1) (r : ℝ) :
    let D := direct (repeated X) (repeated Y)
    let S := ({X 0,X 1} : Set (Space m))
    let T := ({Y 0,Y 1} : Set (Space m))
    let H := geometricBound X Y r
    let G := x169 (X 0) (X 1) (Y 0) (Y 1) r
    D false r = D true r ∧
    (∀ o, D o r ≤ H) ∧
    (∀ o, D o r = H ↔ ∀ d : ℝ, (d:EReal) < H → pathRadius (range X) (range Y) d r < 1) ∧
    (∀ o, D o r = H ↔ ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1,
      pairRate (matTensorPow (geometricArc X s)) (matTensorPow (geometricArc Y t)) o r = D o r) ∧
    sInf (strictSubCosts S T r) = sInf (strictCosts S T r) ∧
    G ≤ ↑(sInf (strictCosts S T r)) ∧
    (G = ↑(sInf (strictCosts S T r)) ↔
      ∃ Z ∈ S, ∃ t ∈ Icc (0:ℝ) 1,
        strongRate {Z} {geometricArc Y t} r = strongRate S T r) := by
  exact ⟨semidefinite_direct_eq hx hy r,fun o => geometricBound_upper hx hy o r,
    fun o => x168_semidefinite_radius hx hy o r,fun o => geometricBound_pair hx hy o r,
    x169_tight (semidefinite_testing_family hx tx) (semidefinite_testing_family hy ty) r⟩

end QuantumSpectral

#print axioms QuantumSpectral.semidefinite_testing_family
#print axioms QuantumSpectral.x168_semidefinite_radius
#print axioms QuantumSpectral.x168_semidefinite_cut
#print axioms QuantumSpectral.x168_semidefinite_strict
#print axioms QuantumSpectral.x168_semidefinite_iff
#print axioms QuantumSpectral.semidefinite_testing_bounds
