import NxDegreeBound

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped Kronecker

variable {m g : ℕ} {D I O E : Type}

def carryAtom (a : Atom m D I O) (b : E × E) : Atom m D (I × E) (O × E) :=
  (a.1,((a.2.1.1,b.1),(a.2.1.2,b.2)),((a.2.2.1,b.1),(a.2.2.2,b.2)))

def carryStep (x : OpIndex m D (O × E)) : OpIndex m D O :=
  (x.1,x.2.1.1,x.2.2.1)

def carrySide (x : OpIndex m D (O × E)) : E × E :=
  (x.2.1.2,x.2.2.2)

scoped notation "Carry" => (fun (E : Type) [DecidableEq E] {m : ℕ} {D I O : Type}
    (A : Super m D I O) =>
  (Matrix.of fun (x : OpIndex m D (O × E)) (y : OpIndex m D (I × E)) =>
    ite (carrySide x = carrySide y) (A (carryStep x) (carryStep y)) 0))

variable [DecidableEq D] [DecidableEq I] [DecidableEq O] [DecidableEq E]

theorem carry_atom_apply (a : Atom m D I O) (b : E × E) (x : OpIndex m D (O × E))
    (y : OpIndex m D (I × E)) :
    AtomMat (carryAtom a b) x y =
      if carrySide x = b ∧ carrySide y = b then AtomMat a (carryStep x) (carryStep y) else 0 := by
  simp only [carryAtom,carrySide,carryStep,Matrix.of_apply,Matrix.single_apply,
    Prod.ext_iff,ite_mul,one_mul,zero_mul]
  split_ifs <;> first | rfl | solve_by_elim | tauto

variable [Fintype D] [Fintype I] [Fintype O] [Fintype E] {M : ℝ}

omit [Fintype D] [Fintype I] [Fintype O] in
theorem carry_atom_sum (E : Type) [Fintype E] [DecidableEq E] (a : Atom m D I O) :
    Carry E (AtomMat a) = ∑ b : E × E, AtomMat (carryAtom a b) := by
  ext x y
  rw [Matrix.sum_apply]
  simp only [carry_atom_apply,ite_and,sum_ite_eq,mem_univ,ite_true]
  simp only [Matrix.of_apply,eq_comm (a := carrySide x) (b := carrySide y)]

theorem carry_nu (E : Type) [Fintype E] [DecidableEq E] (hM : 1 ≤ M)
    (A : Super m D I O) :
    Nu M (Carry E A) ≤ (Fintype.card E:ℝ)^2 * Nu M A := by
  have h0 : Carry E (0 : Super m D I O) = 0 := by ext x y; simp
  have ha (A B : Super m D I O) : Carry E (A+B) = Carry E A + Carry E B := by
    ext x y
    simp only [Matrix.of_apply,Matrix.add_apply]
    split <;> simp
  have hs (z : ℂ) (A : Super m D I O) : Carry E (z • A) = z • Carry E A := by
    ext x y
    simp only [Matrix.of_apply,Matrix.smul_apply]
    split <;> simp
  refine nu_test (sq_nonneg _) (fun A => Nu M (Carry E A)) ?_ ?_ ?_ ?_ A
  · rw [h0,nu_zero hM]
  · intro A B
    rw [ha]
    exact nu_add_le hM _ _
  · intro z A
    rw [hs]
    exact nu_smul_le hM _ _
  · intro a
    rw [carry_atom_sum]
    refine (nu_sum_le hM _ _).trans ?_
    have he : (∑ _ : E × E, AtomWeight M a) = (Fintype.card E:ℝ)^2 * AtomWeight M a := by
      rw [sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul,sq]
    rw [← he]
    exact sum_le_sum fun b _ => nu_atom_le hM (carryAtom a b)

end NoncommutingTargetRates
