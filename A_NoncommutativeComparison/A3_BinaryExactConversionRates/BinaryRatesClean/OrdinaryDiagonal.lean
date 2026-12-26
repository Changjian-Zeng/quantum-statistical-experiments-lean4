import OrdinaryLaw
import UnitaryRead

noncomputable section
namespace SingleSign
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge JointGrid WindowBridge CongruentForms
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {L D : Type} [Fintype D] [DecidableEq D] {c : L → ℝ} {g : Packet L → ℝ}

def ordinaryPacket (x : D → L → ℝ) : Packet L :=
  packetOf (fun i => Matrix.diagonal (fun j => (Real.exp (x j i) : ℂ)))
    (fun _ => Matrix.PosDef.diagonal fun _ => Complex.pos_iff.mpr ⟨Real.exp_pos _,rfl⟩)

variable [Fintype L]

theorem ordinary_move (r : Ordinary c g) {X Y : Packet L} (e : X.D ≃ Y.D)
    (h : ∀ i, (Y.val i).submatrix e e = X.val i) : g X = g Y := by
  symm
  apply r.unitary Y X (permute e) (permute_iso e) (permute_coiso e)
  intro i
  rw [← h i,← permute_sandwich,Matrix.mul_assoc _ (permute e)ᴴ,
    permute_iso,Matrix.mul_one]

theorem ordinary_empty (r : Ordinary c g) (X : Packet L) [IsEmpty X.D] : g X = 0 := by
  let _ : IsEmpty (X.sum X).D := inferInstanceAs (IsEmpty (X.D ⊕ X.D))
  have a : g (X.sum X) = g X :=
    ordinary_move r (Equiv.equivOfIsEmpty _ _) (fun _ => Subsingleton.elim _ _)
  rw [r.add] at a
  linarith

theorem ordinary_option (r : Ordinary c g) (x : Option D → L → ℝ) :
    g (ordinaryPacket x) =
      g (ordinaryPacket (fun j => x (some j))) + g (scalarInput (x none)) := by
  let e : D ⊕ Unit ≃ Option D := (Equiv.optionEquivSumPUnit D).symm
  rw [← r.add]
  symm
  apply ordinary_move r e
  intro i
  change (Matrix.diagonal (fun j => (Real.exp (x j i) : ℂ))).submatrix e e =
    Matrix.fromBlocks (Matrix.diagonal (fun j => (Real.exp (x (some j) i) : ℂ)))
      0 0 (Real.exp (x none i) • (1:Sq Unit))
  rw [Matrix.submatrix_diagonal_equiv]
  ext (a|a) (b|b) : 1
  · simp [Matrix.diagonal_apply,e]
  · simp
  · simp
  · cases a
    cases b
    simp [e,Complex.real_smul]

theorem ordinary_value (r : Ordinary c g) (x : D → L → ℝ) :
    g (ordinaryPacket x) = ∑ j, Real.exp (∑ i, x j i * c i) := by
  refine Fintype.induction_empty_option
    (P := fun E _ => ∀ [DecidableEq E] (y : E → L → ℝ),
      g (ordinaryPacket y) = ∑ j, Real.exp (∑ i, y j i * c i)) ?_ ?_ ?_ D x
  · intro E D _ e ih _ x
    classical
    let _ := Fintype.ofEquiv D e.symm
    have h : g (ordinaryPacket (fun j => x (e j))) = g (ordinaryPacket x) := by
      apply ordinary_move r e
      exact fun i => Matrix.submatrix_diagonal_equiv (fun j => (Real.exp (x j i) : ℂ)) e
    rw [← h,ih,← e.sum_comp (fun j => Real.exp (∑ i, x j i * c i))]
  · intro _ x
    let _ : IsEmpty (ordinaryPacket x).D := inferInstanceAs (IsEmpty PEmpty)
    rw [ordinary_empty r]
    simp
  · intro D _ ih de x
    classical
    let d (E : Type) [DecidableEq E] : DecidableEq (Option E) := inferInstance
    cases show d D = de from Subsingleton.elim _ _
    rw [ordinary_option r,ih,r.scalar,Fintype.sum_option,add_comm]

theorem ordinary_diagonal (r : Ordinary c g) (X : Packet L) (U : Matrix X.D D ℂ)
    (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1) (x : D → L → ℝ)
    (diag : ∀ i, Uᴴ * X.val i * U = Matrix.diagonal (fun j => (Real.exp (x j i) : ℂ))) :
    g X = ∑ j, Real.exp (∑ i, x j i * c i) := by
  have h (i : L) : U * (Matrix.diagonal (fun j => (Real.exp (x j i) : ℂ))) =
      X.val i * U := by
    rw [← diag i,← Matrix.mul_assoc,← Matrix.mul_assoc,hv,Matrix.one_mul]
  exact (r.unitary (ordinaryPacket x) X U hu hv h).symm.trans (ordinary_value r x)

theorem ordinary_diagonal_pos [Nonempty D] (r : Ordinary c g) (X : Packet L)
    (U : Matrix X.D D ℂ) (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1) (x : D → L → ℝ)
    (diag : ∀ i, Uᴴ * X.val i * U = Matrix.diagonal (fun j => (Real.exp (x j i) : ℂ))) :
    (∀ j, 0 < Real.exp (∑ i, x j i * c i)) ∧ 0 < g X := by
  rw [ordinary_diagonal r X U hu hv x diag]
  exact ⟨fun _ => exp_pos _,Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty⟩

end SingleSign

#print axioms SingleSign.ordinaryPacket
#print axioms SingleSign.ordinary_move
#print axioms SingleSign.ordinary_empty
#print axioms SingleSign.ordinary_option
#print axioms SingleSign.ordinary_value
#print axioms SingleSign.ordinary_diagonal
#print axioms SingleSign.ordinary_diagonal_pos
