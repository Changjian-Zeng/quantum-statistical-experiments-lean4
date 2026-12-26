import NestStrictWindow
import MixedTargets

noncomputable section
namespace ArcRates
open Matrix QuantumCommon BlockDiagMemory QCert Filter Topology
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000
variable {G : Type} [Fintype G] [DecidableEq G] {ρ σ : Sq G}

theorem strict_radius (hr : IsQuantumState ρ) (hs : IsQuantumState σ)
    (lt : LinearMap.range σ.mulVecLin < LinearMap.range ρ.mulVecLin) :
    ∃ p c : ℝ, 0 < p ∧ p ≤ 1 ∧ 1 < c ∧ ∀ (m : ℕ) (d : ℝ),
      0 ≤ d → d ≤ p / (p + m*(c-1)) →
      plainBlocks (mixedTarget ρ σ d) (binaryRows ρ σ) (m+1) m := by
  obtain ⟨p,c,hp,pp,hc,v⟩ := strict_window_exists hr hs lt
  refine ⟨p,c,hp,pp,hc,fun m d hd dl => ?_⟩
  have e : firstMix ρ σ d = repairPerturb ρ σ d := by
    rw [firstMix,repairPerturb,Complex.coe_smul,Complex.coe_smul]
  rw [mixedTarget,e]
  exact v m d hd dl

theorem strict_repair (hr : IsQuantumState ρ) (hs : IsQuantumState σ)
    (lt : LinearMap.range σ.mulVecLin < LinearMap.range ρ.mulVecLin) (m : ℕ) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), plainBlocks (mixedTarget ρ σ d) (binaryRows ρ σ) (m+1) m := by
  obtain ⟨p,c,hp,_,hc,v⟩ := strict_radius hr hs lt
  have : 0 < c-1 := sub_pos.mpr hc
  have l : 0 < p / (p + (m:ℝ)*(c-1)) := by positivity
  filter_upwards [Ioo_mem_nhdsGT l] with d hd
  exact v m d hd.1.le hd.2.le

end ArcRates
#print axioms ArcRates.strict_radius
#print axioms ArcRates.strict_repair
