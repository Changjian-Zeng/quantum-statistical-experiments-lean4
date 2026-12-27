import PacketLayer
import PacketStates

noncomputable section
namespace PacketSystems
open Matrix QCert BlockDiagMemory JointGrid QuantumCommon
open RowCompare (Layer layer_plus layer_times)
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 140000
variable {L : Type}

def weight (L : Type) (p : ℝ) (hp : 0 < p) : Input L :=
  ⟨{ D := Unit, val := fun _ => p • (1 : Sq Unit),
     hp := fun _ => Matrix.PosDef.one.smul hp }, inferInstanceAs (Nonempty Unit)⟩

theorem fixed_matrix_change {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {A : Sq I} {B : Sq J}
    {p : ℝ} (hp : 0 < p) (ha : A.trace = (p:ℂ)) (hb : B.trace = (p:ℂ))
    (ps : B.PosSemidef) : Exact (fun _ : L => A) (fun _ => B) := by
  have h : IsQuantumState (p⁻¹ • B) := by
    refine ⟨ps.smul (inv_pos.mpr hp).le,?_⟩
    rw [trace_smul,hb,Complex.real_smul,Complex.ofReal_inv,inv_mul_cancel₀
      (Complex.ofReal_ne_zero.mpr hp.ne')]
  obtain ⟨F,e⟩ := constant_state_channel I _ h
  refine ⟨F,fun _ => ?_⟩
  rw [e,ha]
  exact smul_inv_smul₀ hp.ne' B

theorem flag_trace {I J : Type} [Fintype I] [Fintype J] (A : Sq I) (B : Sq J) :
    (fromBlocks A 0 0 B).trace = A.trace + B.trace := by
  simp [trace,Fintype.sum_sum_type]

theorem weight_trace (p : ℝ) : (p • (1 : Sq Unit)).trace = (p:ℂ) := by
  simp [trace_smul,Complex.real_smul]

theorem scalar_sum (L : Type) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    state (weight L (p+q) (add_pos hp hq)) =
      state (weight L p hp) + state (weight L q hq) := by
  rw [← state_stack,state_eq]
  have ht := weight_trace (p+q)
  have hu : (fromBlocks (p • (1 : Sq Unit)) 0 0 (q • (1 : Sq Unit))).trace = ((p+q:ℝ):ℂ) :=
    by rw [flag_trace,weight_trace,weight_trace,Complex.ofReal_add]
  have a : (p • (1 : Sq Unit)).PosDef := Matrix.PosDef.one.smul hp
  have b : (q • (1 : Sq Unit)).PosDef := Matrix.PosDef.one.smul hq
  have u : ((p+q) • (1 : Sq Unit)).PosDef := Matrix.PosDef.one.smul (add_pos hp hq)
  have left := fixed_matrix_change (L:=L) (add_pos hp hq) hu ht u.posSemidef
  have right := fixed_matrix_change (L:=L) (add_pos hp hq) ht hu (positive_sum a b).posSemidef
  constructor
  · exact left
  · exact right

theorem scalar_mul (L : Type) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    state (weight L (p*q) (mul_pos hp hq)) =
      state (weight L p hp) * state (weight L q hq) := by
  rw [← state_join]
  refine relabel_eq (Equiv.prodUnique Unit Unit).symm (fun _ => ?_)
  change (((p • (1 : Sq Unit)) ⊗ₖ (q • (1 : Sq Unit))).submatrix
    (Equiv.prodUnique Unit Unit).symm (Equiv.prodUnique Unit Unit).symm) = (p*q) • (1 : Sq Unit)
  ext x y : 1
  simp [kroneckerMap_apply,Complex.real_smul,Subsingleton.elim x y]

def coef (L : Type) (p : ℝ) : Layer (System L) :=
  if h : 0 < p then Layer.block (state (weight L p h)) else 0

theorem coef_zero (L : Type) : coef L 0 = 0 := by simp [coef]

theorem weight_one (L : Type) : state (weight L 1 zero_lt_one) = 1 := by
  change _ = state (atom L)
  refine relabel_eq (Equiv.refl Unit) (fun _ => ?_)
  change (1 : Sq Unit) = (1 : ℝ) • (1 : Sq Unit)
  rw [one_smul]

theorem coef_one (L : Type) : coef L 1 = 1 := by
  rw [coef,dite_eq_left zero_lt_one,weight_one]
  rfl

theorem coef_add (L : Type) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    coef L (p+q) = coef L p + coef L q := by
  rcases hp.eq_or_lt with e|hp
  · rw [← e,zero_add,coef_zero,zero_add]
  rcases hq.eq_or_lt with e|hq
  · rw [← e,add_zero,coef_zero,add_zero]
  unfold coef
  rw [dite_eq_left (add_pos hp hq),dite_eq_left hp,dite_eq_left hq,scalar_sum,layer_plus]

theorem coef_mul (L : Type) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    coef L (p*q) = coef L p * coef L q := by
  rcases hp.eq_or_lt with e|hp
  · rw [← e,zero_mul,coef_zero,zero_mul]
  rcases hq.eq_or_lt with e|hq
  · rw [← e,mul_zero,coef_zero,mul_zero]
  unfold coef
  rw [dite_eq_left (mul_pos hp hq),dite_eq_left hp,dite_eq_left hq,scalar_mul,layer_times]

end PacketSystems
