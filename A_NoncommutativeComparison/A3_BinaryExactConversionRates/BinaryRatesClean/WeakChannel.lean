import WeakPath
import QuantumCommon.Choi
import QuantumCommon.SpanConst
import QuantumCommon.SignedTest

noncomputable section
namespace ArcRates
open QuantumCommon Matrix BlockDiagMemory QCert Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1300000

variable {G : Type} [Fintype G] [DecidableEq G]
  {ρ σ A H K F : Sq G} {a : ℝ}

theorem corrects_equal (hs : IsQuantumState σ) : Corrects σ σ := by
  obtain ⟨T,t⟩ := constant_state_channel G σ hs
  intro d _
  refine Eventually.of_forall fun B h => ⟨T,?_⟩
  intro i
  fin_cases i
  · change T.apply B = firstMix σ σ d
    rw [t,h.2,one_smul,firstMix,← add_smul,sub_add_cancel,one_smul]
  · change T.apply σ = σ
    rw [t,hs.2,one_smul]

def defect (a : ℝ) (K : Sq G) := 1 - a • (Kᴴ * K)

def restore (a : ℝ) (K H σ F : Sq G) : Sq G →ₗ[ℂ] Sq G where
  toFun M := a • (K * M * Kᴴ) + ((defect a K) * M).trace • σ + (H*M).trace • F
  map_add' := by
    intro M N
    simp only [Matrix.mul_add,Matrix.add_mul,trace_add,add_smul,smul_add]
    abel
  map_smul' := by
    intro z M
    simp only [RingHom.id_apply,Matrix.mul_smul,Matrix.smul_mul,trace_smul,smul_add,
      smul_eq_mul,mul_smul,smul_comm a z]

theorem restore_choi (a : ℝ) (K H σ F : Sq G) :
    let v : G × G → ℂ := fun x => K x.2 x.1
    choiOnPairs (restore a K H σ F) = a • vecMulVec v (star v) +
      ((defect a K)ᵀ ⊗ₖ σ + Hᵀ ⊗ₖ F) := by
  intro v
  ext ⟨b,i⟩ ⟨c,j⟩
  simp [choiOnPairs,restore,Matrix.mul_apply,Matrix.single_apply,ite_and,Matrix.trace,
    mul_ite,ite_mul,vecMulVec,v,Matrix.conjTranspose_apply,add_assoc]

theorem defect_trace (a : ℝ) (K M : Sq G) :
    (defect a K * M).trace = M.trace - a • (K*M*Kᴴ).trace := by
  rw [defect,Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,trace_sub,trace_smul,
    trace_mul_comm (K*M) Kᴴ,Matrix.mul_assoc Kᴴ]

theorem restore_channel (ha : 0 ≤ a) (hs : IsQuantumState σ) (hf : F.trace = 0)
    (h : ((defect a K)ᵀ ⊗ₖ σ + Hᵀ ⊗ₖ F).PosSemidef) :
    ∃ T : CPTPMap G G, ∀ M, T.apply M = restore a K H σ F M := by
  apply (channel_iff_kraus _).mp
  apply (channel_iff_choi _).mpr
  constructor
  · intro M
    change (a • (K*M*Kᴴ) + (defect a K*M).trace • σ + (H*M).trace • F).trace = M.trace
    rw [trace_add,trace_add,trace_smul,trace_smul,trace_smul,hf,hs.2,smul_zero,
      smul_eq_mul,mul_one,add_zero,defect_trace]
    abel
  · rw [restore_choi]
    exact ((posSemidef_vecMulVec_self_star _).smul ha).add h

def remainderAt (a : ℝ) (K ρ σ A : Sq G) : Sq G :=
  firstMix ρ σ (1-a) - a • (K*A*Kᴴ) - (defect a K*A).trace • σ

theorem remainder_trace (a : ℝ) (K : Sq G) (hr : IsQuantumState ρ) (hs : IsQuantumState σ)
    (hp : IsQuantumState A) : (remainderAt a K ρ σ A).trace = 0 := by
  rw [remainderAt,trace_sub,trace_sub,trace_smul,trace_smul,hs.2,smul_eq_mul,mul_one,
    defect_trace,hp.2,firstMix,trace_add,trace_smul,trace_smul,hr.2,hs.2,
    ← add_smul,sub_add_cancel,one_smul,sub_self]

theorem restore_exact (ha : 0 ≤ a) (hr : IsQuantumState ρ) (hs : IsQuantumState σ)
    (hp : IsQuantumState A) (fixK : K*σ*Kᴴ = σ)
    (hz : (H * σ).trace = 0) (hu : (H * A).trace = 1)
    (h : ((defect a K)ᵀ ⊗ₖ σ + Hᵀ ⊗ₖ remainderAt a K ρ σ A).PosSemidef) :
    Exact (binaryRows A σ) (binaryRows (firstMix ρ σ (1-a)) σ) := by
  obtain ⟨T,t⟩ := restore_channel ha hs (remainder_trace a K hr hs hp) h
  refine ⟨T,fun i => ?_⟩
  rw [t]
  fin_cases i
  · change a • (K*A*Kᴴ) + (defect a K*A).trace • σ +
      (H*A).trace • remainderAt a K ρ σ A = firstMix ρ σ (1-a)
    rw [hu,one_smul,remainderAt]
    abel
  · change a • (K*σ*Kᴴ) + (defect a K*σ).trace • σ +
      (H*σ).trace • remainderAt a K ρ σ A = σ
    rw [hz,zero_smul,add_zero,defect_trace,fixK,hs.2,sub_smul,one_smul,smul_assoc,one_smul]
    abel

end ArcRates
#print axioms ArcRates.corrects_equal
#print axioms ArcRates.defect
#print axioms ArcRates.restore
#print axioms ArcRates.restore_choi
#print axioms ArcRates.defect_trace
#print axioms ArcRates.restore_channel
#print axioms ArcRates.remainderAt
#print axioms ArcRates.remainder_trace
#print axioms ArcRates.restore_exact
