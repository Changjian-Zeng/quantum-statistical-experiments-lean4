import QuantumCommon.OrderShortCompressBase

/-! Exact transport of a compression through a positive trace-preserving
map. The support relation gives the weak trace inequality, and equality
fixes the whole compressed operator. -/
namespace QuantumCommon
open QCert Matrix
open scoped ComplexOrder
set_option maxHeartbeats 1600000
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [DecidableEq I] [DecidableEq J] in
private theorem short_sandwich {P X : Sq I} (hp : P.IsHermitian) (hx : X.PosSemidef) :
    (P*X*P).PosSemidef := by
  simpa only [hp.eq] using hx.mul_mul_conjTranspose_same P

omit [DecidableEq J] in
private theorem short_trace_split {P : Sq I} (hp : P*P=P) (Z : Sq I) :
    ((1-P)*Z*(1-P)).trace.re = Z.trace.re - (P*Z*P).trace.re := by
  have e {H : Sq I} (h : H*H=H) : (H*Z*H).trace = (H*Z).trace := by
    rw [trace_mul_comm,← Matrix.mul_assoc,h]
  have hq : (1-P)*(1-P)=1-P := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,hp,sub_self,sub_zero]
  rw [e hq,e hp,Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re]

omit [DecidableEq I] in
private theorem short_transfer (T : PositiveTP J I) {P : Sq I} {E X : Sq J}
    (hp : P.IsHermitian) (he : E.IsHermitian) (hx : X.PosSemidef)
    (hz : P*T.act (E*X*E)*P=0) :
    P*T.act X*P = P*T.act ((1-E)*X*(1-E))*P := by
  have hq : (1-E).IsHermitian := Matrix.isHermitian_one.sub he
  have hz' : P*T.act (E*X*Eᴴ)*P = 0 := by rwa [he.eq]
  have hcross := short_cross_zero T hp hx (1-E) E hz'
  rw [he.eq,hq.eq] at hcross
  have eq : X = (1-E)*X*(1-E) + E*X*E + ((1-E)*X*E + E*X*(1-E)) := by
    simp only [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one]
    abel
  calc
    _ = P*T.act ((1-E)*X*(1-E) + E*X*E + ((1-E)*X*E + E*X*(1-E)))*P :=
      congrArg (fun Y => P*T.act Y*P) eq
    _ = _ := by
      rw [map_add,map_add,Matrix.mul_add,Matrix.mul_add,Matrix.add_mul,Matrix.add_mul,
        hz,hcross,add_zero,add_zero]

private theorem short_trace_identity (T : PositiveTP J I) {P : Sq I} {E X : Sq J}
    (hp : P.IsHermitian) (hp2 : P*P=P) (he : E.IsHermitian) (he2 : E*E=E)
    (hfix : ∀ Y : Sq J, Y.PosSemidef → P*T.act (E*Y*E)*P = T.act (E*Y*E))
    (hx : X.PosSemidef) :
    (P*T.act X*P).trace.re = (E*X*E).trace.re +
      (P*T.act ((1-E)*X*(1-E))*P).trace.re := by
  have hq : (1-P).IsHermitian := Matrix.isHermitian_one.sub hp
  have hz : (1-P)*T.act (E*X*E)*(1-P) = 0 := by
    have h := hfix X hx
    have e : P*T.act (E*X*E) = T.act (E*X*E) := by
      calc
        _ = P * (P*T.act (E*X*E)*P) := congrArg (P * ·) h.symm
        _ = _ := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hp2,h]
    rw [Matrix.sub_mul,Matrix.one_mul,e,sub_self,Matrix.zero_mul]
  have ht := congrArg (fun Y : Sq I => Y.trace.re) (short_transfer T hq he hx hz)
  rw [short_trace_split hp2,short_trace_split hp2,T.trace_eq,T.trace_eq,
    short_trace_split he2] at ht
  linarith only [ht]

theorem short_compress_trace (T : PositiveTP J I) {P : Sq I} {E X : Sq J}
    (hp : P.IsHermitian) (hp2 : P*P=P) (he : E.IsHermitian) (he2 : E*E=E)
    (hfix : ∀ Y : Sq J, Y.PosSemidef → P*T.act (E*Y*E)*P = T.act (E*Y*E))
    (hx : X.PosSemidef) :
    (E*X*E).trace.re ≤ (P*T.act X*P).trace.re := by
  rw [short_trace_identity T hp hp2 he he2 hfix hx]
  have hq : (1-E).IsHermitian := Matrix.isHermitian_one.sub he
  have h := short_sandwich hp (T.positive _ (short_sandwich hq hx))
  exact le_add_of_nonneg_right (Complex.nonneg_iff.mp h.trace_nonneg).1

theorem short_compress (T : PositiveTP J I) {P : Sq I} {E X : Sq J}
    (hp : P.IsHermitian) (hp2 : P*P=P) (he : E.IsHermitian) (he2 : E*E=E)
    (hfix : ∀ Y : Sq J, Y.PosSemidef → P*T.act (E*Y*E)*P = T.act (E*Y*E))
    (hx : X.PosSemidef) (h : (P*T.act X*P).trace.re ≤ (E*X*E).trace.re) :
    P*T.act X*P = T.act (E*X*E) := by
  have hq : (1-E).IsHermitian := Matrix.isHermitian_one.sub he
  have hu := short_sandwich hp (T.positive _ (short_sandwich hq hx))
  have hz : P*T.act ((1-E)*X*(1-E))*P = 0 := by
    rw [short_trace_identity T hp hp2 he he2 hfix hx] at h
    obtain ⟨h₁,h₂⟩ := Complex.nonneg_iff.mp hu.trace_nonneg
    apply hu.trace_eq_zero_iff.mp
    exact Complex.ext (le_antisymm (by rw [Complex.zero_re]; linarith only [h]) h₁) h₂.symm
  rw [short_transfer T hp hq hx hz,sub_sub_cancel,hfix X hx]

end QuantumCommon
