import WeakChannel
import QuantumCommon.AltSepGram

noncomputable section
namespace ArcRates
open QuantumCommon Matrix BlockDiagMemory QCert Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1300000

variable {G : Type} [Fintype G] [DecidableEq G] {ρ σ A : Sq G}

theorem near_definite (h : A.PosDef) :
    ∀ᶠ B in 𝓝 A, B.IsHermitian → B.PosDef := by
  obtain ⟨L,r,hr,hb⟩ := (altPosDef_iff_rat_gram h.1).mp h
  let C := (altRatMatrix L)ᴴ * altRatMatrix L + (r:ℝ) • (1:Sq G)
  have e : ∀ᶠ B : Sq G in 𝓝 A, ∀ i, ∑ j, ‖B i j - C i j‖ < (r:ℝ) := by
    rw [Filter.eventually_all]
    intro i
    have c : Continuous (fun B : Sq G => ∑ j, ‖B i j - C i j‖) :=
      continuous_finsetSum _ fun j _ =>
        ((continuous_id.matrix_elem i j).sub continuous_const).norm
    exact c.continuousAt.eventually (gt_mem_nhds (hb i))
  exact e.mono fun B p hh => (altPosDef_iff_rat_gram hh).mpr ⟨L,r,hr,p⟩

theorem weak_probe (hr : IsQuantumState ρ) (hs : IsQuantumState σ) (ne : ρ ≠ σ) :
    ∃ H : Sq G → Sq G, ContinuousAt H ρ ∧ (∀ B, (H B).IsHermitian) ∧
      (∀ B, (H B * σ).trace = 0) ∧
      ∀ᶠ B in 𝓝 ρ, IsQuantumState B → (H B * B).trace = 1 := by
  obtain ⟨E,he,gap⟩ := binary_distinguish hr hs ne
  let q : ℝ := (E * σ).trace.re
  let p := fun B : Sq G => (E * B).trace.re - q
  let H₀ := E - q • (1 : Sq G)
  have pc : Continuous p :=
    (Complex.continuous_re.comp ((continuous_const.mul continuous_id).matrix_trace)).sub
      continuous_const
  have e : 0 < p ρ := sub_pos.mpr gap
  have ev (B : Sq G) (h : IsQuantumState B) : (H₀ * B).trace = (p B : ℂ) := by
    rw [show H₀ = E - q • (1:Sq G) from rfl,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,
      trace_sub,trace_smul,h.2,Complex.real_smul,mul_one,he.trace_real h]
    exact (Complex.ofReal_sub _ _).symm
  refine ⟨fun B => (p B)⁻¹ • H₀, (pc.continuousAt.inv₀ e.ne').smul continuousAt_const,
    fun B => ?_,fun B => ?_,?_⟩
  · exact (he.1.1.sub ((Matrix.isHermitian_one : (1:Sq G).IsHermitian).smul
      (show IsSelfAdjoint q by simp [IsSelfAdjoint]))).smul
      (show IsSelfAdjoint (p B)⁻¹ by simp [IsSelfAdjoint])
  · rw [Matrix.smul_mul,trace_smul,ev σ hs,show p σ = 0 from sub_self _,
      Complex.ofReal_zero,smul_zero]
  · filter_upwards [pc.continuousAt.eventually (lt_mem_nhds e)] with B hB hb
    rw [Matrix.smul_mul,trace_smul,ev B hb,Complex.real_smul,← Complex.ofReal_mul,
      inv_mul_cancel₀ (ne_of_gt hB),Complex.ofReal_one]

theorem defect_herm (a : ℝ) (K : Sq G) : (defect a K).IsHermitian := by
  exact Matrix.isHermitian_one.sub ((Matrix.posSemidef_conjTranspose_mul_self K).1.smul
    (show IsSelfAdjoint a by simp [IsSelfAdjoint]))

theorem remainder_herm (a : ℝ) (K : Sq G) (hr : IsQuantumState ρ)
    (hs : IsQuantumState σ) (hp : IsQuantumState A) : (remainderAt a K ρ σ A).IsHermitian := by
  have e : IsSelfAdjoint (defect a K * A).trace := by
    change star (defect a K * A).trace = _
    rw [← trace_conjTranspose,conjTranspose_mul,hp.1.1.eq,(defect_herm a K).eq,trace_mul_comm]
  have t : (firstMix ρ σ (1-a)).IsHermitian :=
    (hr.1.1.smul (show IsSelfAdjoint (1-(1-a)) by simp [IsSelfAdjoint])).add
      (hs.1.1.smul (show IsSelfAdjoint (1-a) by simp [IsSelfAdjoint]))
  exact (t.sub ((hp.1.mul_mul_conjTranspose_same K).1.smul
    (show IsSelfAdjoint a by simp [IsSelfAdjoint]))).sub (hs.1.1.smul e)

theorem defect_one (a : ℝ) : defect a (1 : Sq G) = (1-a) • (1 : Sq G) := by
  rw [defect,conjTranspose_one,Matrix.one_mul,sub_smul,one_smul]

theorem remainder_one (a : ℝ) (hr : IsQuantumState ρ) (σ : Sq G) :
    remainderAt a 1 ρ σ ρ = 0 := by
  rw [remainderAt,Matrix.one_mul,conjTranspose_one,Matrix.mul_one,defect_one,Matrix.smul_mul,
    Matrix.one_mul,trace_smul,hr.2,smul_assoc,one_smul,firstMix,sub_sub_cancel]
  abel

end ArcRates
#print axioms ArcRates.near_definite
#print axioms ArcRates.weak_probe
#print axioms ArcRates.defect_herm
#print axioms ArcRates.remainder_herm
#print axioms ArcRates.defect_one
#print axioms ArcRates.remainder_one
