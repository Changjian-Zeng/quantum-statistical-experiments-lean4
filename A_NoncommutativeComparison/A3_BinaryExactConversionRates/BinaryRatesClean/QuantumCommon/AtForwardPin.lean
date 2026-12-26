import QuantumCommon.AtCross
import QuantumCommon.AtAngleLog
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert Real Filter
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2000000
variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D]
    {Z : Fin 2 → Sq I} {X : ℝ → ℝ → ℝ} {n : ℕ}
    {s : Fin 2 → Sq (Fin n → I)} {P : Fin 2 → D → Sq (Fin n → I)}
    {E : D → Sq (Fin n → I)} {a : Fin 2 → D → ℝ} {c : D → ℝ}

theorem atForward_nonzero (hZ : ∀ i, IsQuantumState (Z i)) (hx : AtRead Z X)
    (hn : 0 < n) : fcBlock Z n 0 * fcBlock Z n 1 ≠ 0 := by
  obtain ⟨J,fj,⟨j⟩,t,Q,F,b,d,k,_,_⟩ := hx n hn
  intro he
  have hz := fcBlock_state hZ n
  have hr := k.read hz 2 2 j
  rw [atAngle_power_two (hz 0).1,atAngle_power_two (hz 1).1,he,
    Matrix.mul_zero,trace_zero] at hr
  exact (Complex.ofReal_ne_zero.mpr
    (mul_pos (k.ha j).trace_pos (k.weight_pos 2 2 j)).ne') hr.symm

theorem atForward_pin (hZ : ∀ i, IsQuantumState (Z i)) (hx : AtRead Z X)
    (hn : 0 < n) (h : AtAngleTags (fcBlock Z n) s P E a c) :
    AtBand n X (fun i g => (E g).trace.re*a i g) c := by
  classical
  have := h.nonempty (fcBlock_state hZ n) (atForward_nonzero hZ hx hn)
  intro u v hu hv
  have hn' : (0:ℝ) < n := by positivity
  obtain ⟨g,_,hg⟩ := Finset.exists_min_image Finset.univ (atEntry E a c u v) Finset.univ_nonempty
  have both (ε : ℝ) (he : 0 < ε) :
      (n:ℝ)*X u v ≤ atEntry E a c u v g + ε ∧
      atEntry E a c u v g ≤ n*X u v + 2*log (Fintype.card D) + ε := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (atAngle_log 1 (Fintype.card I) (div_pos he hn'))
    let m := N+1
    have hm : 0 < m := Nat.succ_pos _
    have hm' : (0:ℝ) < m := by positivity
    obtain ⟨J,fj,nj,t,Q,F,b,d,k,hk,hb⟩ := hx m hm
    have hl := hN m (Nat.le_succ _) (Fintype.card J) Fintype.card_pos (by simpa using hk)
    rw [div_le_div_iff₀ hm' hn'] at hl
    obtain ⟨j,hj⟩ := atCross hZ h k hu hv hn g
    have h₀ := mul_le_mul_of_nonneg_right (((hb u v hu hv).1 j).trans hj) hn'.le
    rw [add_mul,mul_right_comm ((m:ℝ)/n) _ (n:ℝ),div_mul_cancel₀ _ hn'.ne'] at h₀
    obtain ⟨i,hi⟩ := (hb u v hu hv).2
    obtain ⟨l,hll⟩ := atCross hZ k h hu hv hm i
    have h₁ := mul_le_mul_of_nonneg_right ((hg l (Finset.mem_univ _)).trans hll) hm'.le
    rw [add_mul,mul_right_comm ((n:ℝ)/m) _ (m:ℝ),div_mul_cancel₀ _ hm'.ne'] at h₁
    change atEntry F b d u v i ≤ _ at hi
    constructor
    · apply (mul_le_mul_iff_left₀ hm').mp
      linarith only [h₀,hl]
    · apply (mul_le_mul_iff_left₀ hm').mp
      linarith only [h₁,hl,mul_le_mul_of_nonneg_left hi hn'.le]
  exact ⟨fun i => (le_of_forall_pos_le_add (fun ε he => (both ε he).1)).trans
    (hg i (Finset.mem_univ _)),g,le_of_forall_pos_le_add (fun ε he => (both ε he).2)⟩
end QuantumCommon
