import PinTableResidual
import PinOrdLimitPower

noncomputable section
namespace StateWindow
open Matrix QuantumCommon QCert BlockDiagMemory PinnedRates Real
open scoped MatrixOrder ComplexOrder Kronecker ComplexConjugate
set_option maxHeartbeats 1800000
variable {I : Type} [Fintype I] [DecidableEq I]
  {A B C D F P Q R : Sq I} {U V W : Sq (I × I)} {a b c : ℝ}

open PinOrd (Projector PowerWindow)
open RegularBridge
variable {E G σ : Sq I} {ρ H β s c δ ε : ℝ} {n : ℕ}

theorem cap_plain (q : Projector Q)
    (w : PowerWindow P Q E F G H β s n) :
    tile (P*(G*G)) (G*G) ≤ exp ((-H+3*β)*n) • tile Q Q := by
  have h := tile_mono w.pgg (q.pos.smul (exp_pos _).le) w.weighted w.bound
  rw [tile_scale,← exp_add,show (-H+2*β)*n+β*n=(-H+3*β)*n by ring] at h
  exact h

theorem cap_ratio (p : P.PosDef) (q : Projector Q)
    (w : PowerWindow P Q E F G H β s n) (gp : P*(G*G) ≤ exp (β*n) • P) :
    tile (P*(G*G)) (G*G) ≤ exp ((-H+3*β)*n) • tile P (P⁻¹*Q) := by
  have t := (compress q p.inv.posSemidef w.qi).1
  rw [w.qi.eq] at t
  have h := tile_mono w.pgg (t.smul (exp_pos _).le) gp w.inverse
  rw [tile_scale,← exp_add,show β*n+(-H+2*β)*n=(-H+3*β)*n by ring] at h
  exact h

theorem cap_conjugate (f : F.IsHermitian) (h : U*Uᴴ ≤ a • tile A B) :
    let R := tile F F * U
    R*Rᴴ ≤ a • tile (F*A*F) (F*B*F) := by
  intro R
  have v := bound_conj (tile F F) h
  rw [tile_conj,f.eq,Matrix.mul_smul,Matrix.smul_mul,tile_mul,tile_mul,
    ← Matrix.mul_assoc F B] at v
  unfold R
  rw [conjTranspose_mul,tile_conj,f.eq,← Matrix.mul_assoc,Matrix.mul_assoc _ U]
  exact v

theorem cap_mass (p : P.PosDef) (q : Projector Q)
    (w : PowerWindow P Q E F G H β s n)
    (tr : Q.trace.re ≤ exp ((H+2*β)*n)) (u : σ ≤ exp (ε*n) • P) :
    (σ * (F * (P⁻¹*Q) * F)).trace.re ≤ exp (ε*n) * exp ((H+3*β)*n) := by
  have t := (compress q p.inv.posSemidef w.qi).1
  rw [w.qi.eq] at t
  have j := t.mul_mul_conjTranspose_same F
  rw [w.fp.isHermitian.eq] at j
  rw [Matrix.trace_mul_comm]
  apply (diff_trace_mono j u).trans
  rw [Matrix.mul_smul,Matrix.trace_smul,Complex.smul_re,smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,w.fm.symm.eq,
    Matrix.mul_assoc F,← Matrix.mul_assoc P,Matrix.mul_nonsing_inv _
      (Matrix.isUnit_iff_isUnit_det _ |>.mp p.isUnit),Matrix.one_mul]
  exact w.size tr

theorem cap_error (p : P.PosDef) (q : Projector Q) (v : Projector V)
    (w : PowerWindow P Q E F G H β s n)
    (gm : Commute V (tile P (P⁻¹*Q)))
    (tr : Q.trace.re ≤ exp ((H+2*β)*n)) (hs : IsQuantumState σ)
    (u : σ ≤ exp (ε*n) • P)
    (h : W*Wᴴ ≤ exp ((-H+3*β)*n) • tile P (P⁻¹*Q)) :
    diffApply (unravel (tile F F * (V*W))) σ ≤
      exp ((6*β+ε)*n + 2*H*n*s) • massPower P (1+2*s) := by
  have t := (compress q p.inv.posSemidef w.qi).1
  rw [w.qi.eq] at t
  have j := t.mul_mul_conjTranspose_same F
  have k := p.posSemidef.mul_mul_conjTranspose_same F
  rw [w.fp.isHermitian.eq] at j k
  have z := cap_conjugate w.fp.isHermitian (compress_cap v (tile_pos p.posSemidef t) gm h)
  apply (test_bound k j hs.1 z).trans
  have d := smul_le_smul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (cap_mass p q w tr u) (exp_pos ((-H+3*β)*n)).le) k.nonneg
  apply d.trans_eq
  rw [w.expand,smul_smul,← exp_add,← exp_add,← exp_add]
  congr 2
  ring

end StateWindow
#print axioms StateWindow.cap_plain
#print axioms StateWindow.cap_ratio
#print axioms StateWindow.cap_conjugate
#print axioms StateWindow.cap_mass
#print axioms StateWindow.cap_error
