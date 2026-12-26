import PinDiffMix

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge WordFixed AnchorLift
open AnchorRates Real Filter
open JointGrid (OpenPowers Packet Full blockChart)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 2000000

variable {L : Type} {w : L → ℝ} {X Y : Packet (Option L)}
    {n : ℕ} {s r t : ℝ}


open JointLift JointGrid
variable {I O E : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype E] {A B a b : ℝ} {T H : Sq I} {K : E → Matrix O I ℂ}

theorem diff_double (h : log 2 ≤ t) : exp t + 1 ≤ exp (2*t) := by
  have l := exp_le_exp.mpr h
  rw [exp_log (by norm_num : (0:ℝ)<2)] at l
  rw [two_mul,exp_add]
  nlinarith

theorem diff_join (ha : 0 ≤ a) (hu : a ≤ 1) (l : log 2 ≤ t)
    (g : T ≤ exp t • (1:Sq I)) (h : H ≤ 1) :
    a • T + H ≤ exp (2*t) • (1:Sq I) := by
  refine (add_le_add (smul_le_smul_of_nonneg_left g ha) h).trans ?_
  rw [smul_smul]
  have z : a * exp t ≤ exp t := mul_le_of_le_one_left (exp_pos _).le hu
  have p := diff_id_le (I:=I) ((add_le_add_left z (1:ℝ)).trans (diff_double l))
  rwa [add_smul,one_smul] at p

theorem diff_success [Finite L] (X : L → Sq I) (hx : ∀ i, (X i).PosDef)
    (hs : IsQuantumState T) (hy : IsQuantumState H) (hp : H.PosDef)
    (hr : 0 < r) (hu : r < 1/4) (lt : log 2 ≤ t)
    (K : E → Sq I) (out : diffApply K T ≤ H) (tr : 1-r ≤ (diffApply K T).trace.re)
    (col : diffAdj K 1 ≤ 1)
    (test : ∀ i, ∃ V : E → Sq I, (∀ j, V j * X i = X i * K j) ∧
      diffApply V 1 ≤ exp t • (1:Sq I) ∧ diffAdj V 1 ≤ exp t • (1:Sq I)) :
    ∃ (D : Type) (_ : Fintype D) (S : D → Sq I),
      (diffApply S T).PosDef ∧ (H - diffApply S T).PosDef ∧
      r ≤ 1 - (diffApply S T).trace.re ∧ 1 - (diffApply S T).trace.re ≤ 4*r ∧
      r • (1:Sq I) ≤ 1 - diffAdj S 1 ∧
      ∀ i, ∃ V : D → Sq I, (∀ j, V j * X i = X i * S j) ∧
        diffApply V 1 ≤ exp (2*t) • (1:Sq I) ∧ diffAdj V 1 ≤ exp (2*t) • (1:Sq I) := by
  obtain ⟨D,fD,U,p,q⟩ := diff_replacement hs hy
  obtain ⟨b,bp,bl,f⟩ := diff_finite U X hx hr
  let a := 1-2*r
  have ap : 0 ≤ a := by unfold a; linarith
  have al : a ≤ 1 := by unfold a; linarith
  have k : a+b ≤ 1-r := by unfold a; linarith
  let S := diffMix K U a b
  have out' : diffApply S T = a • diffApply K T + b • H := by
    rw [show S = _ from rfl,diffMix_apply _ _ ap bp.le,q]
  have top : diffApply S T ≤ (1-r) • H := by
    rw [out']
    refine (add_le_add (smul_le_smul_of_nonneg_left out ap) le_rfl).trans ?_
    rw [← add_smul]
    exact smul_le_smul_of_nonneg_right k hy.1.nonneg
  refine ⟨E ⊕ D,inferInstance,S,?_,?_,?_,?_,?_,?_⟩
  · rw [out',add_comm]
    exact (hp.smul bp).add_posSemidef ((diffApply_pos K hs.1).smul ap)
  · have h := (hp.smul hr).add_posSemidef (Matrix.le_iff.mp top)
    rw [← add_sub_assoc,← add_smul,add_sub_cancel,one_smul] at h
    exact h
  · have h := diff_trace_mono Matrix.PosSemidef.one top
    rw [Matrix.one_mul,Matrix.one_mul,Matrix.trace_smul,Complex.smul_re,smul_eq_mul,hy.2,
      Complex.one_re,mul_one] at h
    linarith
  · rw [out',Matrix.trace_add,Complex.add_re,Matrix.trace_smul,Matrix.trace_smul,
      Complex.smul_re,Complex.smul_re,smul_eq_mul,smul_eq_mul,hy.2,Complex.one_re,mul_one]
    have m := mul_le_mul_of_nonneg_left tr ap
    unfold a at m ⊢
    nlinarith
  · rw [le_sub_iff_add_le,show S = _ from rfl,diffMix_adj _ _ ap bp.le,p,← add_assoc]
    refine (add_le_add (add_le_add le_rfl (smul_le_smul_of_nonneg_left col ap)) le_rfl).trans ?_
    rw [← add_smul,← add_smul]
    simpa only [one_smul] using diff_id_le (I:=I) (show r + a + b ≤ 1 by linarith)
  · intro i
    obtain ⟨V,v,w,x⟩ := test i
    obtain ⟨W,u,y,z⟩ := f i
    refine ⟨diffMix V W a b,diffMix_inter v u,?_,?_⟩
    · rw [diffMix_apply _ _ ap bp.le]
      exact diff_join ap al lt w y
    · rw [diffMix_adj _ _ ap bp.le]
      exact diff_join ap al lt x z

end PinnedRates
#print axioms PinnedRates.diff_double
#print axioms PinnedRates.diff_join
#print axioms PinnedRates.diff_success
