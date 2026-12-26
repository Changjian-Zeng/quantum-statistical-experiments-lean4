import QuantumCommon.OrbitSpan
import QuantumCommon.OrbitFreq
import QuantumCommon.OrbitBranch
import QuantumCommon.OrbitEntries

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {σ : Type} {n k : ℕ}

/-- The selected extreme coefficient forces a whole orbit inside one range. -/
theorem diagonal_orbit_lower {p : Fin 2 → ℝ} (hp : 0 < p 1) (hlt : p 1 < p 0)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) (h01 : Q 0 1 ≠ 0) (hc : ∀ i, Q i 0 ≠ 0)
    {τ : Type} [Fintype τ] (L : τ → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (hu : ∑ j, L j * (L j)ᴴ = 1) (hr : ∀ j, (L j).rank ≤ k)
    (hcomm : ∀ j (t : ℕ), let D := tensorPowerMat (orbitDiag p) n
                    let R := tensorPowerMat Q n * D⁻¹
                    D^t * R * (D⁻¹)^t * L j = L j * (D^t * R * (D⁻¹)^t)) :
    n + 1 ≤ k := by
  have hpos : ∀ i, 0 < p i := by
    intro i
    fin_cases i
    · exact hp.trans hlt
    · exact hp
  let D := tensorPowerMat (orbitDiag p) n
  let R := tensorPowerMat Q n * D⁻¹
  let M := fun t : ℕ => D^t * R * (D⁻¹)^t
  have he : R (fun _ => 0) (fun _ => 1) ≠ 0 := by
    unfold R D
    rw [orbit_column hpos]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ =>
      div_ne_zero h01 (Complex.ofReal_ne_zero.mpr hp.ne')
  obtain ⟨j,hj⟩ := orbit_common_branch L (fun _ => 0) (fun _ => 1) hu
    (fun j => orbit_extreme_commute hp hlt M (orbit_ratio_entry hpos Q)
      (fun t => (hcomm j t).symm) he)
  let w := fun i => Q i 0 / (p 0 : ℂ)
  have hz := Complex.ofReal_ne_zero.mpr (hpos 0).ne'
  have hw (i) : w i ≠ 0 := div_ne_zero (hc _) hz
  apply le_trans _ (hr j)
  apply orbit_word_rank hp hlt hw
  intro t
  have h := hj (M t.val) (hcomm j t.val).symm
  have heq := orbit_first_vector hpos Q n t.val
  change M t.val *ᵥ Pi.single (fun _ => 0) 1 = _ at heq
  rw [heq] at h
  have h0 : ((p 0 : ℂ)^t.val)⁻¹ ^ n ≠ 0 := pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ hz))
  simpa only [inv_smul_smul₀ h0] using
    (LinearMap.range (L j).mulVecLin).smul_mem (((p 0 : ℂ)^t.val)⁻¹ ^ n)⁻¹ h

end QuantumCommon
