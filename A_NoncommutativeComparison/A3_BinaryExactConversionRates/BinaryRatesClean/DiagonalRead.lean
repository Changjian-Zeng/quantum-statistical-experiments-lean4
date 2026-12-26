import LineWeights

noncomputable section
namespace SingleSign
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge JointGrid WindowBridge
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1600000

variable {D L : Type} [Fintype D] [DecidableEq D] {w : L → ℝ} {f : Packet L → ℝ}

def diagonalPacket (w : L → ℝ) (x : D → L → ℝ) : Packet L where
  D := D
  val := fun i => Matrix.diagonal (fun j => (Real.exp (-w i * x j i / 2) : ℂ))
  hp := fun _ => Matrix.PosDef.diagonal fun _ => Complex.pos_iff.mpr ⟨Real.exp_pos _,rfl⟩

theorem diagonal_option (hw : OpenPowers w) (x : Option D → L → ℝ) :
    Equivalent w ((diagonalPacket w (fun j => x (some j))).sum (lineTest w (x none)))
      (diagonalPacket w x) := by
  let e : D ⊕ Unit ≃ Option D := (Equiv.optionEquivSumPUnit D).symm
  apply equiv_move hw e
  intro i
  change (Matrix.diagonal (fun j => (Real.exp (-w i * x j i / 2) : ℂ))).submatrix e e =
    Matrix.fromBlocks (Matrix.diagonal (fun j => (Real.exp (-w i * x (some j) i / 2) : ℂ)))
      0 0 (Real.exp (-w i * x none i / 2) • (1:Sq Unit))
  rw [Matrix.submatrix_diagonal_equiv]
  ext (a|a) (b|b) : 1
  · simp [Matrix.diagonal_apply,e]
  · simp
  · simp
  · cases a
    cases b
    simp [e,Complex.real_smul]

theorem diagonal_sum (hw : OpenPowers w) (r : Reading w f) (x : D → L → ℝ) :
    f (diagonalPacket w x) = ∑ j, f (lineTest w (x j)) := by
  refine Fintype.induction_empty_option
    (P := fun E _ => ∀ [DecidableEq E] (y : E → L → ℝ),
      f (diagonalPacket w y) = ∑ j, f (lineTest w (y j))) ?_ ?_ ?_ D x
  · intro E D _ e ih _ x
    classical
    let _ := Fintype.ofEquiv D e.symm
    have h : Equivalent w (diagonalPacket w (fun j => x (e j))) (diagonalPacket w x) := by
      apply equiv_move hw e
      intro i
      exact Matrix.submatrix_diagonal_equiv (fun j => (Real.exp (-w i * x j i / 2) : ℂ)) e
    rw [← r.equal h,ih,← e.sum_comp (fun i => f (lineTest w (x i)))]
  · intro _ x
    let _ : IsEmpty (diagonalPacket w x).D := inferInstanceAs (IsEmpty PEmpty)
    rw [r.equal (packet_zero hw _),read_zero hw r]
    simp
  · intro D _ ih de x
    classical
    let d (E : Type) [DecidableEq E] : DecidableEq (Option E) := inferInstance
    cases show d D = de from Subsingleton.elim _ _
    rw [← r.equal (diagonal_option hw x),r.add,ih,Fintype.sum_option,add_comm]

variable [Fintype L] [DecidableEq L]

theorem diagonal_value (hw : OpenPowers w) (r : Reading w f) (x : D → L → ℝ) :
    f (diagonalPacket w x) = ∑ j, Real.exp (∑ i, x j i * coeff w f i) := by
  rw [diagonal_sum hw r]
  exact Finset.sum_congr rfl fun j _ => line_formula hw r (x j)

theorem diagonal_read (hw : OpenPowers w) (r : Reading w f) (X : Packet L) (e : D ≃ X.D)
    (x : D → L → ℝ)
    (diag : ∀ i, (X.val i).submatrix e e =
      Matrix.diagonal (fun j => (Real.exp (-w i * x j i / 2) : ℂ))) :
    f X = ∑ j, Real.exp (∑ i, x j i * coeff w f i) := by
  have h : Equivalent w (diagonalPacket w x) X := equiv_move hw e diag
  exact (r.equal h).symm.trans (diagonal_value hw r x)

end SingleSign

#print axioms SingleSign.diagonalPacket
#print axioms SingleSign.diagonal_option
#print axioms SingleSign.diagonal_sum
#print axioms SingleSign.diagonal_value
#print axioms SingleSign.diagonal_read
