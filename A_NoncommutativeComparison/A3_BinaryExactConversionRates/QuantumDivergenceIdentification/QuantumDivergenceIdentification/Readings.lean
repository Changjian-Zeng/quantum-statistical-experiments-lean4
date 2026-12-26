import QuantumDivergenceIdentification.Normalized

noncomputable section
namespace QuantumDivergenceIdentification
open DivergenceBarycenter NestOrder Set
open scoped ENNReal

open Matrix QuantumCommon QCert BlockDiagMemory NestTensor
open scoped Kronecker MatrixOrder ComplexOrder

open JointGrid WordFixed CongruentForms CircleRead ArcOrder RegularBridge WindowBridge PeakForms Real
set_option maxHeartbeats 2000000

def OrdinaryReading (f : Rows → ℝ) : Prop :=
  ∃ Q : Rows → ℝ, Q Rows.blank = 1 ∧
    (∀ x, HasMeet x.val → 0 < Q x) ∧ (∀ x, f x = -log (Q x)) ∧
    (∀ x y, Q (x.product y) = Q x * Q y) ∧
    (∀ x y p hp, Q (rowFlag p hp x y) = p * Q x + (1-p) * Q y)

theorem ordinary_eval (a : Operator) (q : ℝ) (e : a.weight * q = 1)
    (f : Rows → ℝ) (h : ∀ x, f x = -log (evaluate a q (framed x))) :
    OrdinaryReading f := by
  refine ⟨fun x => evaluate a q (framed x),normalized a q,?_,h,?_,?_⟩
  · intro x m
    have : Nonempty (framed x).D := (chart x).nonempty m
    exact eval_pos _ _ _
  · intro x y
    exact (eval_iso a q (tensor_frame x.state y.state (chart x) (chart y)
      (chart (x.product y)))).trans (eval_prod _ _ _ _)
  · intro x y p hp
    exact (eval_iso a q (flag_frame x.state y.state (chart x) (chart y) hp.1
      (sub_pos.mpr hp.2) (rowFlag p hp x y).state (chart (rowFlag p hp x y)))).trans
      (eval_flag a e _ _ hp.1 (sub_pos.mpr hp.2))

theorem ordinary_flip {f : Rows → ℝ} (h : OrdinaryReading f) :
    OrdinaryReading (f ∘ flipped) := by
  obtain ⟨Q,b,n,e,t,r⟩ := h
  exact ⟨Q ∘ flipped,b,fun x hx => n _ (flipped_meet x hx),fun x => e _,
    fun x y => t (flipped x) (flipped y),fun x y => r (flipped x) (flipped y)⟩

theorem ordinary_law {u : Rows} (m : HasMeet u.val) {f : Rows → ℝ} (h : OrdinaryReading f) :
    LogReading u f := by
  obtain ⟨Q,b,n,e,t,r⟩ := h
  exact ⟨-1,Q,by norm_num,b,fun x hx => ⟨n _ (hx.2.2.2.1 m),by simpa using e x⟩,
    fun x y _ _ => t x y,fun x y _ _ => r x y⟩

end QuantumDivergenceIdentification
