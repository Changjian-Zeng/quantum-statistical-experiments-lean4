import PhaseRateCone
import MixedTargets

noncomputable section
namespace ArcRates
open QuantumCommon Matrix BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1600000
variable {G : Type} [Fintype G] [DecidableEq G] {ρ σ : Sq G} {a b : ℝ} {m : ℕ}

omit [Fintype G] [DecidableEq G] in
theorem mix_twice (ρ σ : Sq G) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hb : b ∈ Set.Ioo (0:ℝ) 1) (lt : a < b) :
    ∃ d ∈ Set.Ioo (0:ℝ) 1, firstMix (firstMix ρ σ a) σ d = firstMix ρ σ b := by
  let d := (b-a)/(1-a)
  have p := sub_pos.mpr ha.2
  have e : d*(1-a) = b-a := div_mul_cancel₀ _ p.ne'
  refine ⟨d,⟨div_pos (sub_pos.mpr lt) p,(div_lt_one p).mpr (sub_lt_sub_right hb.2 _)⟩,?_⟩
  rw [firstMix,firstMix,firstMix,smul_add,smul_smul,smul_smul,add_assoc,
    ← add_smul,show (1-d)*(1-a) = 1-b by linarith,show (1-d)*a+d = b by linarith]

theorem reset_finish (hr : IsQuantumState ρ) (hs : IsQuantumState σ)
    {W : Sq (Fin m → G)} (hw : IsQuantumState W) (d : ℝ)
    (p : Emits (binaryRows ρ σ) m (tensorPowerMat σ m)
      (W - d • tensorPowerMat σ m)) :
    Exact (binaryRows (firstMix (tensorPowerMat ρ m) (tensorPowerMat σ m) d)
      (tensorPowerMat σ m)) (binaryRows W (tensorPowerMat σ m)) := by
  obtain ⟨c,_,T,f,t⟩ := p
  change T.apply (tensorPowerMat σ m) = tensorPowerMat σ m at f
  change c • T.apply (tensorPowerMat ρ m) = W - d • tensorPowerMat σ m at t
  have eq := congrArg Matrix.trace t
  rw [trace_smul,T.apply_trace,trace_sub,trace_smul,tensorPowerMat_trace,
    tensorPowerMat_trace,hw.2,hr.2,hs.2,one_pow,Complex.real_smul,Complex.real_smul,
    mul_one,mul_one] at eq
  have k : c = 1-d := Complex.ofReal_injective (by rw [Complex.ofReal_sub,Complex.ofReal_one]; exact eq)
  refine ⟨T,fun i => ?_⟩
  fin_cases i
  · change T.apply (firstMix (tensorPowerMat ρ m) (tensorPowerMat σ m) d) = W
    rw [firstMix,T.apply_add,← Complex.coe_smul,← Complex.coe_smul,T.apply_smul,T.apply_smul,
      Complex.coe_smul,Complex.coe_smul,f,← k,t,sub_add_cancel]
  · exact f

end ArcRates
#print axioms ArcRates.mix_twice
#print axioms ArcRates.reset_finish
