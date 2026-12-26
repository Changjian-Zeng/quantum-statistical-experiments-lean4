import PinTableInitial
import PinTableInterpolate

noncomputable section
namespace StateWindow
open Matrix QuantumCommon QCert BlockDiagMemory PinnedRates Real
open scoped MatrixOrder ComplexOrder Kronecker ComplexConjugate
set_option maxHeartbeats 1800000
variable {I : Type} [Fintype I] [DecidableEq I]
  {A B C D F P Q R : Sq I} {U V W : Sq (I × I)} {a b c : ℝ}

open PinOrd (Projector)
open RegularBridge
variable {σ : Sq I} {ρ H β s c δ ε : ℝ} {n : ℕ}

theorem projected_size (q : Projector Q) (t : Projector V) (gm : Commute V (tile Q Q))
    (row : W*Wᴴ ≤ exp ((-H+3*β)*n) • tile Q Q)
    (tr : Q.trace.re ≤ exp ((H+2*β)*n)) (d : 5*β ≤ δ) :
    diffApply (unravel (V*W)) 1 ≤ exp (δ*n) • (1:Sq I) ∧
    diffAdj (unravel (V*W)) 1 ≤ exp (δ*n) • (1:Sq I) := by
  have g := compress_cap t (tile_pos q.pos q.pos) gm row
  have r := test_bound q.pos q.pos Matrix.PosSemidef.one g
  have l := adj_bound q.pos q.pos Matrix.PosSemidef.one g
  have h : exp ((-H+3*β)*n) * ((1:Sq I)*Q).trace.re ≤ exp (δ*n) := by
    rw [Matrix.one_mul]
    apply (mul_le_mul_of_nonneg_left tr (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    exact (show (-H+3*β)*n+(H+2*β)*n=5*β*n by ring).trans_le
      (mul_le_mul_of_nonneg_right d (Nat.cast_nonneg _))
  have e := (smul_le_smul_of_nonneg_right h q.pos.nonneg).trans
    (smul_le_smul_of_nonneg_left q.bound (exp_pos _).le)
  exact ⟨r.trans e,l.trans e⟩

theorem error_bounds (h : IsQuantumState σ) (z : 0 ≤ a) (w : 0 ≤ b)
    (g : Projector Q) (t : (Q*Q).trace.re ≤ c)
    (mask : tile Q Q * U = U) (r : a * b * c ≤ ρ) (hr : 0 < ρ)
    (qm : ∀ A B : Sq I, A.PosSemidef → B.PosSemidef →
      test (U*Uᴴ) A B ≤ a * (b * A.trace.re * B.trace.re)) :
    diffApply (unravel U) σ ≤ (a*b) • (1:Sq I) ∧
    diffAdj (unravel U) 1 ≤ ρ • (1:Sq I) := by
  constructor
  · apply small_output h.1 (mul_nonneg z w)
    intro A ha
    simpa only [h.2,Complex.one_re,mul_one,mul_assoc] using qm A σ ha h.1
  · apply small_input Matrix.PosSemidef.one hr.le
    intro B hb
    have hz := (Complex.nonneg_iff.mp hb.trace_nonneg).1
    have hQ := g.pos
    have e : test (U*Uᴴ) 1 B = test (U*Uᴴ) (Q*Q) (Q*B*Q) := by
      have g : tile Q Q * (U*Uᴴ) * tile Q Q = U*Uᴴ := by
        have v := congrArg Matrix.conjTranspose mask
        rw [conjTranspose_mul,tile_conj,hQ.isHermitian.eq] at v
        rw [← Matrix.mul_assoc,mask,Matrix.mul_assoc,v]
      conv_lhs => rw [← g]
      rw [test_conj,Matrix.mul_one]
    rw [e]
    have q := hb.mul_mul_conjTranspose_same Q
    rw [hQ.isHermitian.eq] at q
    have v := Matrix.posSemidef_self_mul_conjTranspose Q
    rw [hQ.isHermitian.eq] at v
    refine (qm _ _ v q).trans ?_
    rw [← mul_assoc,← mul_assoc]
    apply mul_le_mul _ _ (Complex.nonneg_iff.mp q.trace_nonneg).1 hr.le
    · exact (mul_le_mul_of_nonneg_left t (mul_nonneg z w)).trans r
    · rw [Matrix.trace_mul_cycle,g.square,Matrix.trace_mul_comm]
      exact g.trace_bound hb

theorem normalized_error (q : Projector Q) (t : Projector V) (g : Commute V (tile Q Q))
    (f : Commute F Q) (h : F.IsHermitian)
    (row : W*Wᴴ ≤ exp ((-H+3*β)*n) • tile Q Q)
    (tr : Q.trace.re ≤ exp ((H+2*β)*n)) (hb : 0 < β)
    (m : ∀ x y : I → ℂ, (star x ⬝ᵥ x).re = 1 → (star y ⬝ᵥ y).re = 1 →
      let u := fun a : I × I => ((F*Q) *ᵥ x) a.1 * conj (((F*Q) *ᵥ y) a.2)
      (star u ⬝ᵥ V *ᵥ u).re ≤ exp (-c*n))
    (u : tile Q Q * W = W)
    (st : IsQuantumState σ)
    (hr : 0 < ρ) (lo : exp ((-c+6*β)*n) ≤ ρ) :
    let R := tile F F * (V*W)
    diffApply (unravel R) σ ≤ exp ((-H+3*β-c)*n) • (1:Sq I) ∧
    diffAdj (unravel R) 1 ≤ ρ • (1:Sq I) := by
  intro R
  have r : exp ((-H+3*β)*n) * exp (-c*n) * exp ((H+2*β)*n) ≤ ρ := by
    rw [← exp_add,← exp_add]
    apply le_trans _ lo
    rw [exp_le_exp]
    nlinarith [mul_nonneg hb.le (Nat.cast_nonneg (α:=ℝ) n)]
  have a : Commute (tile Q Q) (tile F F) := by
    rw [Commute,SemiconjBy,tile_mul,tile_mul,f.eq]
  have mask : tile Q Q * R = R := by
    unfold R
    rw [← Matrix.mul_assoc,a.eq,Matrix.mul_assoc,← Matrix.mul_assoc _ V,g.symm.eq,
      Matrix.mul_assoc V,u]
  rw [show (-H+3*β-c)*n = (-H+3*β)*n + -c*n by ring, exp_add]
  apply error_bounds st (exp_pos _).le (exp_pos _).le q (by rwa [q.square]) mask r hr
  intro A B ha hb'
  have z := test_mono ha hb' (projected_error t q h g f row)
  rw [test_scale] at z
  exact z.trans (mul_le_mul_of_nonneg_left
    (small_test (by rw [Matrix.IsHermitian,conjTranspose_mul,q.hermitian.eq,h.eq,f.eq])
      ha hb' m) (exp_pos _).le)

end StateWindow
#print axioms StateWindow.projected_size
#print axioms StateWindow.error_bounds
#print axioms StateWindow.normalized_error
