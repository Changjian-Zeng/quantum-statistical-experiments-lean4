import QuantumCommon.WinDimension
import QuantumCommon.WinPlain
import QuantumCommon.WinAuxiliary
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000



theorem winAux_pure : winAux 1 * winAux 1 = winAux 1 := by
  change vecProj binTwoE * vecProj binTwoE = vecProj binTwoE
  unfold vecProj
  rw [vecMulVec_mul_vecMulVec, binTwoE_unit, one_smul]

theorem winAux_overlap : (winAux 1 * winAux 0).trace.re = 1/2 := by
  rw [trace_mul_comm]
  have he (i : Fin 2) : vecProj binTwoE i i = ((1/2:ℝ):ℂ) :=
    (mul_comm _ _).trans (binTwoE_weight i)
  change (realDiag winD * vecProj binTwoE).trace.re = 1/2
  simp only [Matrix.trace, diag_apply, realDiag, diagonal_mul, he,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re]
  rw [← Finset.sum_mul,winD_sum,one_mul]

def WinUniform (k : ℕ) (pure : Bool) (d : ℕ) : Prop :=
  ∀ (U V : Type) [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (A : Sq U) (B : Sq V) (J : Matrix U Unit ℂ) (L : Matrix V Unit ℂ),
    State A → State B → Jᴴ * J = 1 → Lᴴ * L = 1 → BinScreen A B J L k →
    WinReturn A J B L pure d

theorem winUniform_two {k : ℕ} (hk : k ≤ 10) (pure : Bool) : WinUniform k pure 2 := by
  intro U V _ _ _ _ A B J L ha hb hj hl hs
  obtain ⟨T,ht,hg⟩ := winAux_exact ⟨ha.1.posSemidef,ha.2⟩ ⟨hb.1.posSemidef,hb.2⟩ hj hl hs hk
  refine ⟨winAux 0,winAux 1,winAux_states 0,winAux_states 1,by rw [winAux_overlap]; norm_num,
    fun _ => winAux_pure,T,?_⟩
  intro i
  fin_cases i
  · exact ht
  · have h := hg 1
    rw [Matrix.mul_one,Matrix.mul_one] at h
    exact h

theorem winReturn_one {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {A : Sq U} {B : Sq V} {J : Matrix U Unit ℂ} {L : Matrix V Unit ℂ}
    {pure : Bool} {d : ℕ} (hd : d ≤ 1)
    (h : WinReturn A J B L pure d) : Exact ![A,J*Jᴴ] ![B,L*Lᴴ] := by
  obtain ⟨D,S,hD,hS,_,_,he⟩ := h
  have hC : ∀ i : Fin 2, IsQuantumState (![D,S] i) := by
    intro i; fin_cases i
    · exact hD
    · exact hS
  let _ : Subsingleton (Fin d) := ⟨fun i j => Fin.ext (by omega)⟩
  exact binOne_remove hC hC he

/-- The upper bound uses the same physical pair for all instances.
    Even allowing a different pair on each instance cannot reduce it. -/
theorem winUniform_optimal {k : ℕ} (h9 : 9 ≤ k) (h10 : k ≤ 10) (pure : Bool) :
    IsLeast {d : ℕ | WinUniform k pure d} 2 := by
  refine ⟨winUniform_two h10 pure,?_⟩
  intro d hd
  change WinUniform k pure d at hd
  by_contra! h
  obtain ⟨A,B,J,L,ha,hb,hj,hl,hs,hn⟩ := winSpec_nine
  exact hn (winReturn_one (by omega : d ≤ 1)
    (hd _ _ A B J L ha hb hj hl (winScreen_mono hs h9)))

end QuantumCommon
