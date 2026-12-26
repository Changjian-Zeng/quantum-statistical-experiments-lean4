import QuantumCommon.OrbitBasis
import QuantumCommon.OrbitDiagonal
import QuantumCommon.OrbitPhysicalNormalize

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {σ : Type} {n k : ℕ}

/-- A faithful qubit row and a noncommuting positive row suffice.
The second row can have rank one. -/
theorem qubit_power_rank_lower (X : σ → Matrix (Fin 2) (Fin 2) ℂ)
    (a b : σ) (ha : (X a).PosDef) (hb : (X b).PosSemidef)
    (hne : X a * X b ≠ X b * X a)
    (h : RankExact k (fun i => tensorPowerMat (X i) n)
      (fun i => tensorPowerMat (X i) n)) : n+1 ≤ k := by
  obtain ⟨p,U,hv,hd,h1,hl,h01,hcol⟩ := orbit_nonzero_entries ha hb hne
  let V := tensorPowerMat U n
  have hV : Vᴴ * V = 1 := by
    unfold V
    rw [tensorPowerMat_conjTranspose,tensorPowerMat_mul,hv,tensorPowerMat_one]
  let Y := fun i => tensorPowerMat (Uᴴ * X i * U) n
  have hY : RankExact k Y Y := by
    simpa only [Y,V,tensorPowerMat_conjTranspose,tensorPowerMat_mul] using
      rankExact_unitary (fun i => tensorPowerMat (X i) n) V hV h
  have hi : Function.Injective U.mulVec := by
    intro x y he
    have hs := congrArg (fun z => Uᴴ *ᵥ z) he
    simpa only [mulVec_mulVec,hv,one_mulVec] using hs
  have hpa : (Y a).PosDef := tensorPowerMat_posDef (ha.conjTranspose_mul_mul_same hi) n
  obtain ⟨_,L,hu,hr,hc⟩ := rankExact_orbit Y a hpa hY
  apply diagonal_orbit_lower h1 hl _ h01 hcol L hu hr
  intro j t
  simpa only [Y,hd] using hc j b t

theorem qubit_power_memory_lower (X : σ → Matrix (Fin 2) (Fin 2) ℂ)
    (a b : σ) (ha : (X a).PosDef) (hb : (X b).PosSemidef)
    (hne : X a * X b ≠ X b * X a)
    (h : ViaMemory k (fun i => tensorPowerMat (X i) n)
      (fun i => tensorPowerMat (X i) n)) : n+1 ≤ k :=
  qubit_power_rank_lower X a b ha hb hne ((memory_rank_iff _ _ _).mp h)

end QuantumCommon
