import RowChoice

noncomputable section
namespace RowTransform
open QuantumCommon RowLists ListSpectrum RowCompare
open scoped Classical ENNReal
set_option maxHeartbeats 2500000
variable {T : Type} {X : Table T}

def totalMass (A : System X) : T → ℝ :=
  Quotient.lift (s := sameTable (X := X)) mass (fun _ _ h => funext (mass_eq h.1)) A

theorem total_pos (A : System X) (t : T) : 0 < totalMass A t :=
  Quotient.inductionOn A fun _ => mass_pos _ _

theorem total_equal (A : System X) (i j : T) (h : X.row i = X.row j) :
    totalMass A i = totalMass A j := by
  refine Quotient.inductionOn A fun a => ?_
  change mass a i = mass a j
  rw [mass,mass,a.equal i j h]

theorem total_prod (A B : System X) : totalMass (A*B) = totalMass A * totalMass B := by
  refine Quotient.inductionOn₂ A B fun a b => ?_
  exact funext (mass_prod a b)

theorem total_sum (A B : System X) : totalMass (A+B) = totalMass A + totalMass B := by
  refine Quotient.inductionOn₂ A B fun a b => ?_
  funext i
  change (∑ j : a.I ⊕ b.I, Sum.elim (a.row i) (b.row i) j) =
    (∑ j, a.row i j) + ∑ j, b.row i j
  rw [Fintype.sum_sum_type]
  rfl

theorem total_lift (A : Laws X) : totalMass (record A) = 1 := funext A.val.norm

theorem total_one (X : Table T) : totalMass (1 : System X) = 1 := by
  funext i
  change ∑ _ : Unit, (1:ℝ) = 1
  simp

theorem total_weight (X : Table T) {p : ℝ} (hp : 0 < p) :
    totalMass (state (weight X p hp)) = fun _ => p := by
  funext i
  change ∑ _ : Unit, p = p
  simp

def ray (X : Table T) (s : T → ℝ) (hp : ∀ i, 0 < s i)
    (he : ∀ i j, X.row i = X.row j → s i = s j) : ArrayTable X where
  I := Unit
  row i _ := s i
  nn i _ := (hp i).le
  equal i j h := by rw [he i j h]
  inc _ j _ _ _ := (hp j).ne'
  common := ⟨(),fun i => (hp i).ne'⟩

def density (A : System X) := state (ray X (totalMass A) (total_pos A) (total_equal A))

def inverse (A : System X) := state (ray X (fun i => (totalMass A i)⁻¹)
  (fun i => inv_pos.mpr (total_pos A i)) (fun i j h => by rw [total_equal A i j h]))

theorem total_ray (s : T → ℝ) (hp : ∀ i, 0 < s i)
    (he : ∀ i j, X.row i = X.row j → s i = s j) :
    totalMass (state (ray X s hp he)) = s := by
  funext i
  change ∑ _ : Unit, s i = s i
  simp

theorem total_density (A : System X) : totalMass (density A) = totalMass A :=
  total_ray _ _ _

theorem inverse_density (A : System X) : inverse A * density A = 1 := by
  unfold inverse density
  change state (join _ _) = state (atom X)
  exact relabel_eq (Equiv.prodUnique Unit Unit) (fun i _ => inv_mul_cancel₀ (total_pos A i).ne')

theorem inverse_eq {A B : System X} (h : totalMass A = totalMass B) : inverse A = inverse B := by
  unfold inverse
  exact relabel_eq (Equiv.refl Unit) (fun i _ => congrArg Inv.inv (congrFun h i))

theorem inverse_one {A : System X} (h : totalMass A = 1) : inverse A = 1 := by
  unfold inverse
  change _ = state (atom X)
  exact relabel_eq (Equiv.refl Unit) (fun i _ => by change (totalMass A i)⁻¹ = 1; simp [h])

theorem inverse_record (A : ArrayTable X) :
    inverse (state A) * state A = record (⟨normal A,normal_domain A⟩ : Laws X) := by
  unfold inverse
  change state (join _ A) = state (embed (normal A) (normal_domain A))
  refine relabel_eq (Equiv.uniqueProd A.I Unit) fun t i => ?_
  change (mass A t)⁻¹ * A.row t i.2 = A.row t i.2 / mass A t
  rw [div_eq_mul_inv,mul_comm]

theorem normal_record (A : System X) : ∃ L : Laws X, inverse A * A = record L :=
  Quotient.inductionOn A fun a => ⟨_,inverse_record a⟩

theorem as_record {A : System X} (h : totalMass A = 1) : ∃ L : Laws X, A = record L := by
  obtain ⟨L,e⟩ := normal_record A
  rw [inverse_one h,one_mul] at e
  exact ⟨L,e⟩

end RowTransform

#print axioms RowTransform.totalMass
#print axioms RowTransform.total_pos
#print axioms RowTransform.total_equal
#print axioms RowTransform.total_prod
#print axioms RowTransform.total_sum
#print axioms RowTransform.total_lift
#print axioms RowTransform.total_one
#print axioms RowTransform.total_weight
#print axioms RowTransform.ray
#print axioms RowTransform.density
#print axioms RowTransform.inverse
#print axioms RowTransform.total_ray
#print axioms RowTransform.total_density
#print axioms RowTransform.inverse_density
#print axioms RowTransform.inverse_eq
#print axioms RowTransform.inverse_one
#print axioms RowTransform.inverse_record
#print axioms RowTransform.normal_record
#print axioms RowTransform.as_record
