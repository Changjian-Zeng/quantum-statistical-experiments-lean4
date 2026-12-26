import QuantumCommon.OrderShortBetaTensor
import QuantumCommon.EdgeCritical

/-! Endpoint secondary scales for two explicit families of states. -/
namespace QuantumCommon
open QCert Matrix Real BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1400000

theorem short_beta_critical : shortBeta criticalA criticalB = 1/4 := by
  have hx : 0 < commonProfile criticalA criticalB 0 := by rw [critical_zero]; norm_num
  have h := short_beta_max criticalA_state.1 criticalB_state.1 hx
  refine le_antisymm ?_ (h.2 ⟨hx,by norm_num,criticalA,criticalA_state,?_,?_⟩)
  · obtain ⟨_,_,W,hw,hA,hB⟩ := h.1
    rw [critical_zero,Complex.ofReal_one,one_smul] at hA
    have e := short_eq_of_order hA (by rw [criticalA_state.2,hw.2])
    rw [← e] at hB
    let y := shortBeta criticalA criticalB
    change (criticalB - (y:ℂ) • criticalA).PosSemidef at hB
    rw [criticalB,criticalA,bernState,bernState,← diagonal_smul,
      diagonal_sub,posSemidef_diagonal_iff] at hB
    have hu := (Complex.nonneg_iff.mp (hB 0)).1
    norm_num [bernLaw,sub_nonneg] at hu
    change y ≤ 1/4
    linarith
  · rw [critical_zero,Complex.ofReal_one,one_smul,sub_self]
    exact PosSemidef.zero
  · rw [criticalB,criticalA,bernState,bernState,← diagonal_smul,
      diagonal_sub,posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num [bernLaw,Complex.nonneg_iff]

theorem short_beta_cross {x y : ℝ} (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1) :
    shortBeta (crossLeft x) (crossRight y) = y := by
  have ha := crossLeft_state (x:=x) ⟨hx.1.le,hx.2⟩
  have hb := crossRight_state (x:=y) ⟨hy.1.le,hy.2⟩
  have e := cross_endpoint hx hy
  have hp : 0 < commonProfile (crossLeft x) (crossRight y) 0 := e.1.symm ▸ hx.1
  have h := short_beta_max ha.1 hb.1 hp
  let W : Sq (Fin 3) := diagonal ![1,0,0]
  refine le_antisymm ?_ (h.2 ⟨hp,hy.1,W,⟨?_,?_⟩,?_,?_⟩)
  · obtain ⟨_,hz,Z,hZ,hA,hB⟩ := h.1
    obtain ⟨t,ht⟩ := order_tilt_of_scaled hz hp hA
    apply le_trans _ e.2.le
    rw [profile_one_swap ha.1 hb.1]
    apply (profile_zero_scaled_traces hb.1 ha.1).2
    refine ⟨t,_,hZ.1.smul (show (0:ℂ) ≤ (shortBeta (crossLeft x) (crossRight y):ℂ)
      by exact_mod_cast hz.le),hB,ht,?_⟩
    rw [trace_smul,hZ.2,smul_eq_mul,mul_one,Complex.ofReal_re]
  · rw [posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> simp
  · simp [W,trace_diagonal,Fin.sum_univ_succ]
  · rw [e.1]
    unfold W crossLeft
    rw [← diagonal_smul,diagonal_sub,posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> simp [sub_nonneg]
    exact_mod_cast hx.2
  · unfold W crossRight
    rw [← diagonal_smul,diagonal_sub,posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> simp [sub_nonneg]
    exact_mod_cast hy.2

end QuantumCommon
