import RowSystems

noncomputable section
namespace RowCompare
open QuantumCommon RowLists ListSpectrum
open scoped Classical ENNReal
set_option maxHeartbeats 2200000
variable {T : Type} {X : Table T}

def project (a : System X) : Classes T :=
  Quotient.lift (s := sameTable (X := X)) (fun A => point (normal A))
    (fun _ _ h => Quotient.sound ⟨prior_normal h.1,prior_normal h.2⟩) a

theorem project_domain [Fintype T] (hx : shared X) (a : System X) :
    project a ∈ cone (point X) :=
  Quotient.inductionOn a fun A => (domain_iff hx).mp (normal_domain A)

theorem project_order {a b : System X} (h : reaches a b) : project a ≤ project b := by
  revert h
  exact Quotient.inductionOn₂ a b fun _ _ => prior_normal

theorem mass_prod (A B : ArrayTable X) (i : T) :
    mass (join A B) i = mass A i * mass B i := by
  change (∑ p : A.I × B.I, A.row i p.1 * B.row i p.2) = (∑ a, A.row i a) * ∑ b, B.row i b
  rw [Fintype.sum_prod_type,Finset.sum_mul_sum]

theorem project_prod (a b : System X) : project (a*b) = project a + project b := by
  refine Quotient.inductionOn₂ a b fun A B => ?_
  change point (normal (join A B)) = point (tensor (normal A) (normal B))
  refine same (Equiv.refl (A.I × B.I)) fun t i => ?_
  change A.row t i.1 * B.row t i.2 / mass (join A B) t =
    A.row t i.1 / mass A t * (B.row t i.2 / mass B t)
  rw [mass_prod,div_mul_div_comm]

theorem project_one (X : Table T) : project (1 : System X) = 0 := by
  change point (normal (atom X)) = point (vac T)
  refine same (Equiv.refl Unit) fun t i => ?_
  change (1:ℝ) / (∑ _ : Unit, (1:ℝ)) = 1
  simp

theorem project_pow (a : System X) (n : ℕ) : project (a^n) = n • project a := by
  induction n with
  | zero => rw [pow_zero,project_one,zero_smul]
  | succ n ih => rw [pow_succ,project_prod,ih,succ_nsmul]

def lift (X Y : Table T) (hy : Y ∈ domain X) : System X := state (embed Y hy)

theorem project_lift {Y : Table T} (hy : Y ∈ domain X) : project (lift X Y hy) = point Y := by
  change point (normal (embed Y hy)) = point Y
  refine same (Equiv.refl Y.I) fun t i => ?_
  change Y.row t i / (∑ j, Y.row t j) = Y.row t i
  rw [Y.norm,div_one]

theorem lift_prod [Fintype T] (hx : shared X) {Y Z : Table T}
    (hy : Y ∈ domain X) (hz : Z ∈ domain X) :
    lift X (tensor Y Z) (domain_tensor hx hy hz) = lift X Y hy * lift X Z hz := by
  apply Quotient.sound
  exact ⟨refl _,refl _⟩

theorem lift_one [Fintype T] (hx : shared X) : lift X (vac T) (domain_zero hx) = 1 := by
  apply Quotient.sound
  exact ⟨refl _,refl _⟩

end RowCompare

#print axioms RowCompare.project
#print axioms RowCompare.project_domain
#print axioms RowCompare.project_order
#print axioms RowCompare.mass_prod
#print axioms RowCompare.project_prod
#print axioms RowCompare.project_one
#print axioms RowCompare.project_pow
#print axioms RowCompare.lift
#print axioms RowCompare.project_lift
#print axioms RowCompare.lift_prod
#print axioms RowCompare.lift_one
