import SupportRateGain
import WeakSection
import QuantumCommon.BinStartSupply

noncomputable section
namespace ArcRates
open QuantumCommon Matrix BlockDiagMemory QCert Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {G D : Type} [Fintype G] [DecidableEq G] [Fintype D] [DecidableEq D]
  {ρ σ : Sq G} {R S V P : Sq D}

theorem gain_projected (hr : IsQuantumState ρ) (hs : IsQuantumState σ) (ne : ρ ≠ σ)
    (hR : IsQuantumState R) (hS : IsQuantumState S) (hp : V.PosDef)
    (pv : P * V * Pᴴ = S) (pr : P * R * Pᴴ = R) (ps : P * S * Pᴴ = S) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ γ ∈ Set.Ioc (0 : ℝ) a,
      Exact (binaryRows ρ σ) (binaryRows (γ • R + (1-γ) • S) S) := by
  obtain ⟨H, _, hh, hz, hu⟩ := weak_probe hr hs ne
  obtain ⟨a, ha, lt, p⟩ := gain_near (hh ρ) (hR.1.1.sub hS.1.1) hp
  refine ⟨a, ha, lt, ?_⟩
  intro γ hg
  have hf : (γ • (R - S)).trace = 0 := by
    rw [trace_smul, trace_sub, hR.2, hS.2, sub_self, smul_zero]
  have e : γ • R + (1-γ) • S = S + γ • (R-S) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  rw [e]
  refine gain_exact hr hs hS.2 hf (hu.self_of_nhds hr) (hz ρ) ?_
  have w := (p γ hg).mul_mul_conjTranspose_same ((1 : Sq G) ⊗ₖ P)
  rw [conjTranspose_kronecker, conjTranspose_one, Matrix.mul_add, Matrix.add_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, pv,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, pr, ps] at w
  exact w

theorem gain_outside (hr : IsQuantumState ρ) (hs : IsQuantumState σ)
    (h : ¬ LinearMap.range ρ.mulVecLin ≤ LinearMap.range σ.mulVecLin)
    (hR : IsQuantumState R) (hS : IsQuantumState S) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ γ ∈ Set.Ioc (0 : ℝ) a,
      Exact (binaryRows ρ σ) (binaryRows (γ • R + (1-γ) • S) S) := by
  obtain ⟨he, hz, ht, hq, hu⟩ := binMiss_data (Z := σ) hr
  obtain ⟨Φ, hp⟩ := extract_flag_uniform ρ σ _ _ hr hs he.1 he.2 hz ht
  let q := binMiss ρ σ
  have t : Exact (binaryRows ρ σ) (flagSingle (1-q)) := by
    refine ⟨Φ, fun i => ?_⟩
    simpa [binaryRows, q] using hp 0 i
  obtain ⟨a, ha, al⟩ := exists_between (sub_pos.mpr (binMiss_lt hr h))
  have l : a < 1 := al.trans_le (sub_le_self _ hq)
  refine ⟨a, ha, l, ?_⟩
  intro γ hg
  have b : 0 < 1 - γ := sub_pos.mpr (hg.2.trans_lt l)
  have y : IsQuantumState (γ • R + (1-γ) • S) := by
    have w := firstMix_state hR hS (d := 1 - γ) ⟨b, sub_lt_self _ hg.1⟩
    rwa [firstMix, sub_sub_cancel] at w
  apply exact_trans t
  apply (binStart_prepare y hS hq hu).mpr
  have k : 0 ≤ 1 - γ - q := by
    change a < 1 - q at al
    linarith only [al, hg.2]
  rw [Complex.coe_smul, add_sub_assoc, ← sub_smul]
  exact (hR.1.smul hg.1.le).add (hS.1.smul k)

theorem gain_all (hr : IsQuantumState ρ) (hs : IsQuantumState σ) (ne : ρ ≠ σ) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ γ ∈ Set.Ioc (0 : ℝ) a,
      Exact (binaryRows ρ σ)
        (binaryRows (γ • (ρ ⊗ₖ ρ) + (1-γ) • (σ ⊗ₖ σ)) (σ ⊗ₖ σ)) := by
  have hR : IsQuantumState (ρ ⊗ₖ ρ) :=
    ⟨hr.1.kronecker hr.1, by rw [trace_kronecker, hr.2, one_mul]⟩
  have hS : IsQuantumState (σ ⊗ₖ σ) :=
    ⟨hs.1.kronecker hs.1, by rw [trace_kronecker, hs.2, one_mul]⟩
  by_cases h : LinearMap.range ρ.mulVecLin ≤ LinearMap.range σ.mulVecLin
  · obtain ⟨P, _, _, _, pp, ps, pv⟩ := weak_section hs.1
    have pr : P * ρ = ρ := by
      apply Matrix.ext_of_mulVec_single
      intro j
      have r : ρ *ᵥ Pi.single j 1 ∈ LinearMap.range ρ.mulVecLin := ⟨_, rfl⟩
      obtain ⟨x, hx⟩ := h r
      change σ *ᵥ x = ρ *ᵥ Pi.single j 1 at hx
      rw [← Matrix.mulVec_mulVec, ← hx, Matrix.mulVec_mulVec, ps]
    have z : σ * Pᴴ = σ := by
      simpa only [conjTranspose_mul, hs.1.1.eq] using congrArg Matrix.conjTranspose ps
    have u : ρ * Pᴴ = ρ := by
      simpa only [conjTranspose_mul, hr.1.1.eq] using congrArg Matrix.conjTranspose pr
    refine gain_projected (P := P ⊗ₖ P) hr hs ne hR hS (pv.kronecker pv) ?_ ?_ ?_
    · rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_add,
        Matrix.mul_sub, Matrix.mul_one, pp, sub_self, add_zero, ps, z]
    · rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, pr, u]
    · rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, ps, z]
  · exact gain_outside hr hs h hR hS

end ArcRates
#print axioms ArcRates.gain_projected
#print axioms ArcRates.gain_outside
#print axioms ArcRates.gain_all
