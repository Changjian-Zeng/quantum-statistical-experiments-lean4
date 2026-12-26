import PinTableAssemble
import PinTableCap
import PinOrdLimitFactor

noncomputable section
namespace StateWindow
open Matrix QuantumCommon QCert BlockDiagMemory PinnedRates Real
open scoped MatrixOrder ComplexOrder Kronecker ComplexConjugate
set_option maxHeartbeats 1800000
variable {I : Type} [Fintype I] [DecidableEq I]
  {A B C D F P Q R : Sq I} {U V W : Sq (I × I)} {a b c : ℝ}

open PinOrd PinRev RegularBridge
open scoped MatrixOrder

variable {n : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {S : Sq D} {M : Sq (Fin n → D)}
    {T : Sq ((Fin n → D) × (Fin n → D))} {H β s c δ ρ ε r : ℝ}

theorem central_pair (m : Compression n H β M) (v : PinRev.Window n r T) :
    Commute T (tile M M) ∧ Commute T (tile 1 M) := by
  have u (R : Rot D) : pairRep n R = tile (wordRep n R) (wordRep n R)ᴴ := by
    rw [pairRep,tile]
    rfl
  have g (R : Rot D) : Commute M (wordRep n R)ᴴ := by
    rw [← word_inv]
    exact m.inv _
  constructor
  · apply v.central
    intro R
    rw [u,tile_mul,tile_mul,(g R).eq,(show Commute M (wordRep n R) from m.inv R.val).eq]
  · apply v.central
    intro R
    rw [u,tile_mul,tile_mul,(g R).eq,Matrix.one_mul,Matrix.mul_one]

theorem central_ratio (m : Compression n H β M) (v : PinRev.Window n r T) (p : S.PosDef) :
    Commute T (tile (tensorPowerMat S n) ((tensorPowerMat S n)⁻¹*M)) := by
  have g : Commute T (tile (tensorPowerMat S n) (tensorPowerMat S n)⁻¹) :=
    modular_commute T (fun _ => v.inv _) p
  have a := (central_pair m v).2.mul_right g
  rwa [tile_mul,Matrix.one_mul] at a

theorem bound_ratio (p : P.PosDef) (h : A.PosSemidef)
    (hs : 0 < s) (hb : 0 < β) (ne : ε ≤ β)
    (rate : (8+6*s)*β ≤ s*c)
    (lo : exp ((-c*s/(1+2*s))*n) ≤ ρ)
    (a : A ≤ exp ((-H+3*β-c)*n) • (1:Sq I))
    (b : A ≤ exp ((6*β+ε)*n+2*H*n*s) • massPower P (1+2*s)) :
    A ≤ ρ • P := by
  apply le_trans _ (smul_le_smul_of_nonneg_right lo p.posSemidef.nonneg)
  apply interpolate p h (show 1 < 1+2*s by linarith) a b
  rw [← mul_assoc (1+2*s),mul_div_cancel₀ _ (show 1+2*s ≠ 0 by positivity)]
  have v : (2*s)*(-H+3*β-c) + (6*β+ε) + 2*H*s ≤ -c*s := by
    nlinarith only [rate,ne,hb]
  linarith only [mul_le_mul_of_nonneg_right v (Nat.cast_nonneg (α:=ℝ) n)]

theorem assemble : Assemble := by
  intro D fd dd B H β s c δ ρ ε n Q E G σ V P F pB st hb hs _ _ hr hρ ne hδ rate lo top
    q e m tr w v loss state u b j
  have p : P.PosDef := tensorPowerMat_posDef pB n
  have sp : IsQuantumState P := tensorPowerMat_isQuantumState st n
  have pr : Projector V := ⟨v.herm,v.idem⟩
  obtain ⟨W,hW,mask,gp⟩ := w.factor p q
  have plain := (le_of_eq hW).trans (cap_plain q w)
  have ratio := (le_of_eq hW).trans (cap_ratio p q w gp)
  have gv := (central_pair m v).1
  have gn := (Commute.one_left _).sub_left gv
  have gr := (Commute.one_left _).sub_left (central_ratio m v pB)
  let R := tile F F * ((1-V) * W)
  refine ⟨V*W,R,by rw [← Matrix.mul_assoc,v.idem],?_⟩
  have cmp : Commute Q P := m.inv B
  have eq : Commute E P := (e.center P (Commute.refl _)).symm
  have qp := q.product e.toProjector (e.center Q cmp)
  have norm := initial_bounds sp state qp (cmp.mul_left eq)
    (initial_tile hW w.fp.isHermitian w.restore w.recover) hr hρ b j
  rw [← initial_factor W F V] at norm
  have h := normalized_error q (project_sub pr) gn w.fq w.fp.isHermitian plain tr hb
    (c := c) loss mask state hr lo
  have peak := cap_error p q (project_sub pr) w gr tr state u ratio
  have upper := bound_ratio p (diffApply_pos (unravel R) state.1) hs hb ne rate top h.1 peak
  have out := projected_size q pr gv plain tr (show 5*β ≤ δ by linarith)
  exact ⟨sp,state,norm.1,norm.2.1,norm.2.2,upper,h.2,out.1,out.2⟩

end StateWindow
#print axioms StateWindow.central_pair
#print axioms StateWindow.central_ratio
#print axioms StateWindow.bound_ratio
#print axioms StateWindow.assemble
