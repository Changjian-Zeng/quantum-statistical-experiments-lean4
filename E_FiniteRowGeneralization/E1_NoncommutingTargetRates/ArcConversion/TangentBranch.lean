import TangentSuccess
import PacketWeights

noncomputable section
namespace OrderFamily
open Matrix QuantumCommon QCert BlockDiagMemory Real Filter Topology
open JointGrid JointLift CongruentForms RegularBridge PinnedRates
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1900000

variable {L I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
  {b : L} {X Y : L → Sq I} {t : ℝ}

open PacketSystems

theorem map_definite {O : Type} [Fintype O] [DecidableEq O] {A B : Sq I}
    (K : E → Matrix O I ℂ) (ha : A.PosSemidef) (hb : B.PosDef)
    (h : (diffApply K A).PosDef) : (diffApply K B).PosDef := by
  obtain ⟨p,l⟩ := RayForms.trace_dominate ha hb
  let v := (B⁻¹ * A).trace.re + 1
  have hv : 0 < v := add_pos_of_nonneg_of_pos p one_pos
  have e : A ≤ v • B :=
    l.trans (smul_le_smul_of_nonneg_right (le_add_of_nonneg_right one_pos.le)
      hb.posSemidef.nonneg)
  have k := smul_le_smul_of_nonneg_left e (inv_pos.mpr hv).le
  rw [inv_smul_smul₀ hv.ne'] at k
  have w := diff_apply_mono K k
  have a : diffApply K (v⁻¹ • A) = v⁻¹ • diffApply K A := by
    simp only [diffApply,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]
  rw [a] at w
  simpa only [add_sub_cancel] using
    (h.smul (inv_pos.mpr hv)).add_posSemidef (Matrix.le_iff.mp w)

theorem flag_unit {A : Sq Unit} (h : A.PosSemidef) (p : A.trace.re ≤ 1) : A ≤ 1 := by
  have eq : A = A.trace.re • (1 : Sq Unit) := by
    ext i j : 1
    have e : A.trace = (A.trace.re:ℂ) :=
      Complex.ext rfl (Complex.nonneg_iff.mp h.trace_nonneg).2.symm
    rw [Matrix.smul_apply,Complex.real_smul,← e,Subsingleton.elim i j,Matrix.one_apply_eq,
      mul_one]
    simp [Matrix.trace]
  have e := smul_le_smul_of_nonneg_right p (show (0 : Sq Unit) ≤ 1 from PosSemidef.one.nonneg)
  rw [one_smul] at e
  exact eq.trans_le e

theorem split_channel {A : Sq I} (ha : IsQuantumState A) (S : E → Sq I)
    (s : 0 ≤ 1 - diffAdj S 1) (h : 0 < 1 - (diffApply S A).trace.re) :
    ∃ (F : Sq I → Sq Unit) (Φ : CPTPMap I (I ⊕ Unit)),
      (∀ T, Φ.apply T = fromBlocks (diffApply S T) 0 0 (F T)) ∧
      F A = (1 - (diffApply S A).trace.re) • (1:Sq Unit) ∧
      ∀ T : Sq I, T.PosDef → T.trace = 1 → (F T).PosDef ∧ F T ≤ 1 := by
  obtain ⟨J,fJ,K,e,k⟩ := diff_failure S ha s
  have g : diffAdj (diffSum S K) 1 = 1 := by rw [diffSum_col,e,add_sub_cancel]
  have ch : ∑ j, (diffSum S K j)ᴴ * diffSum S K j = 1 :=
    by simpa only [diffAdj,Matrix.mul_one] using g
  let Φ := kraus_channel (diffSum S K) ch
  have a (T : Sq I) : Φ.apply T = fromBlocks (diffApply S T) 0 0 (diffApply K T) := by
    rw [show Φ = _ from rfl,kraus_channel_apply]
    exact diffSum_row S K T
  refine ⟨diffApply K,Φ,a,k,fun T ht tr => ?_⟩
  have d : (diffApply K A).PosDef := by rw [k];exact PosDef.one.smul h
  have b := map_definite K ha.1 ht d
  refine ⟨b,flag_unit b.posSemidef ?_⟩
  have v := Φ.apply_trace T
  rw [a,flag_trace,tr] at v
  have u := congrArg Complex.re v
  rw [Complex.add_re,Complex.one_re] at u
  linarith [(Complex.nonneg_iff.mp (diffApply_pos S ht.posSemidef).trace_nonneg).1]

end OrderFamily
