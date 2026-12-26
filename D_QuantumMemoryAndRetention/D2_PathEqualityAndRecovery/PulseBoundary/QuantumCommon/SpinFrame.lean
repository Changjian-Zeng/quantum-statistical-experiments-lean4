import QuantumCommon.SpinUnitary
import QuantumCommon.SpinPositive
import QuantumCommon.SpinRootGain
import QuantumCommon.EnergyChoice

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


variable {G B T : Type} [Fintype G] {c s : ℝ} {h : ℕ}

def spinFrame (c s : ℝ) (U : Matrix G (Fin (h+1)) ℂ) := U * spinMatrix c s h

theorem spin_frame_gram (U : Matrix G (Fin (h+1)) ℂ) (hu : Uᴴ * U = 1) :
    Uᴴ * spinFrame c s U = spinMatrix c s h := by
  rw [spinFrame, ← Matrix.mul_assoc,hu, Matrix.one_mul]

theorem spin_frame_unit (U : Matrix G (Fin (h+1)) ℂ) (hu : Uᴴ * U = 1)
    (hcs : c^2+s^2=1) : (spinFrame c s U)ᴴ * spinFrame c s U = 1 := by
  unfold spinFrame
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ,hu,
    Matrix.one_mul, spin_unitary hcs]

def spinZone (c s : ℝ) (h i j : ℕ) : Prop :=
  c * Real.sqrt i ≤ s * Real.sqrt ((h:ℝ)-i) ∧
    (j:ℝ) ≤ (s * Real.sqrt ((h:ℝ)-i) - c * Real.sqrt i)^2

theorem spin_frame_lower (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1)
    (i j : Fin (h+1)) (hz : spinZone c s h i j) :
    spinFactor c s h i j (spinRoot c s h j) ≤ spinEntry c s h i j := by
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  rw [← spin_coeff_zero]
  by_cases h0 : i.val = 0
  · simp [h0]
  have hl : i.val < h := by
    have ha := hz.1
    by_contra! hle
    have hh : h = i.val := by omega
    rw [show (h:ℝ) = i.val by exact_mod_cast hh,sub_self, Real.sqrt_zero, mul_zero] at ha
    have : 0 < i.val := by omega
    exact (not_lt.mpr ha) (by positivity)
  exact spin_root_corner hc hs hu (Nat.le_of_lt_succ j.isLt) (by omega) hl hz.1 hz.2

theorem spin_frame_angle (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1)
    (d : B → ℕ) (E E' : B → ℝ) {β β' w D p a : ℝ} (t L : T → ℝ)
    (U : ∀ b, Matrix G (Fin (d b+1)) ℂ) (hU : ∀ b, (U b)ᴴ * U b = 1)
    (hw : 0 ≤ w)
    (he : ∀ b q i j, energyZone d E β w D (t q) b i → energyZone d E' β' w D p b j →
      spinZone c s (d b) i j ∧
      4*a*L q ≤ w * spinFactor c s (d b) i j (spinRoot c s (d b) j)) :
    energyAngle d E E' β β' w D p t L a U (fun b => spinFrame c s (U b)) := by
  intro b q i j hi hj
  rw [spin_frame_gram _ (hU b)]
  obtain ⟨hz,hh⟩ := he b q i j hi hj
  exact hh.trans (mul_le_mul_of_nonneg_left (spin_frame_lower hc hs hu i j hz) hw)

end QuantumCommon
