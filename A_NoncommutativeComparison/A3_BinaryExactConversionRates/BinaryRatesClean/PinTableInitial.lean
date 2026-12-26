import PinTableCompress
import PinTableData

noncomputable section
namespace StateWindow
open Matrix QuantumCommon QCert BlockDiagMemory PinnedRates Real
open scoped MatrixOrder ComplexOrder Kronecker ComplexConjugate
set_option maxHeartbeats 1800000
variable {I : Type} [Fintype I] [DecidableEq I]
  {A B C D F P Q R : Sq I} {U V W : Sq (I × I)} {a b c : ℝ}

open PinOrd (Projector)
variable {σ : Sq I} {ρ : ℝ}

theorem test_equal (h : U*Uᴴ = tile A B) (p : A.PosSemidef)
    (q : B.PosSemidef) (f : σ.PosSemidef) :
    diffApply (unravel U) σ = (σ*B).trace.re • A := by
  have e (T : Sq I) : (T * diffApply (unravel U) σ).trace.re =
      (T * ((σ*B).trace.re • A)).trace.re := by
    rw [← test_apply,h,test_tile q f,Matrix.mul_smul,Matrix.trace_smul,Complex.smul_re,
      smul_eq_mul,mul_comm]
  have a := (diffApply_pos (unravel U) f).isHermitian
  have b := p.isHermitian.smul (show IsSelfAdjoint (σ*B).trace.re by simp [IsSelfAdjoint])
  exact le_antisymm (trace_order a b fun T _ => (e T).le) (trace_order b a fun T _ => (e T).ge)

theorem initial_bounds (p : IsQuantumState P) (g : IsQuantumState σ)
    (q : Projector Q) (m : Commute Q P)
    (h : U*Uᴴ = tile (P*Q) Q) (r : 0 < ρ) (l : ρ < 1)
    (x : 1-ρ ≤ (P*Q).trace.re) (y : 1-ρ ≤ (σ*Q).trace.re) :
    diffApply (unravel U) σ ≤ P ∧ 1-2*ρ ≤ (diffApply (unravel U) σ).trace.re ∧
    diffAdj (unravel U) 1 ≤ (1:Sq I) := by
  have a := compress q p.1 m
  rw [m.eq] at a
  rw [test_equal h a.1 q.pos g.1]
  have k := q.trace_bound g.1
  rw [g.2,Complex.one_re] at k
  refine ⟨(smul_le_of_le_one_left a.1.nonneg k).trans a.2,?_,?_⟩
  · rw [Matrix.trace_smul,Complex.smul_re,smul_eq_mul]
    apply le_trans _ (mul_le_mul y x (sub_pos.mpr l).le ((sub_pos.mpr l).le.trans y))
    nlinarith [sq_nonneg ρ]
  · have u := adj_bound a.1 q.pos Matrix.PosSemidef.one
      (show U*Uᴴ ≤ (1:ℝ) • tile (P*Q) Q by rw [one_smul,h])
    have j := q.trace_bound p.1
    rw [p.2,Complex.one_re] at j
    rw [Matrix.one_mul,one_mul] at u
    exact u.trans ((smul_le_of_le_one_left q.pos.nonneg j).trans q.bound)

theorem initial_factor (Z : Sq (I × I)) (F : Sq I) (V : Sq (I × I)) :
    initial F (V*Z) (tile F F*((1-V)*Z)) = unravel (tile F F*Z) := by
  funext j
  rw [initial,dressed,← unfold_tile,← Matrix.mul_assoc,← Matrix.mul_assoc]
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul]
  ext i k : 1
  simp [unravel]

theorem initial_tile {E G : Sq I} (h : U*Uᴴ = tile (P*(G*G)) (G*G))
    (fh : F.IsHermitian) (u : F*(P*(G*G))*F = P*E) (v : F*(G*G)*F = E) :
    tile F F*U*(tile F F*U)ᴴ = tile (P*E) E := by
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ U,h,tile_conj,fh.eq,
    tile_mul,tile_mul,u,← Matrix.mul_assoc F,v]

end StateWindow
#print axioms StateWindow.test_equal
#print axioms StateWindow.initial_bounds
#print axioms StateWindow.initial_factor
#print axioms StateWindow.initial_tile
