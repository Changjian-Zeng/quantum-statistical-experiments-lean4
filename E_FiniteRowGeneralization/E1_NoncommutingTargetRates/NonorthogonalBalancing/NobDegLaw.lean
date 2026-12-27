import NobDegBase

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D : Type} [DecidableEq D] {m : ℕ}

theorem slotEmbed_mem (s : Finset (Fin m)) {g : ℕ} (h : s.card ≤ g) (A : Sq (s → D)) :
    slotEmbed s A ∈ degreeSpace D m g :=
  Submodule.subset_span ⟨s,h,A,rfl⟩

theorem slotEmbed_add (s : Finset (Fin m)) (A B : Sq (s → D)) :
    slotEmbed s (A+B) = slotEmbed s A + slotEmbed s B := by
  ext x y
  simp only [slotEmbed,Matrix.of_apply,Matrix.add_apply]
  split <;> simp

theorem slotEmbed_smul (s : Finset (Fin m)) (a : ℂ) (A : Sq (s → D)) :
    slotEmbed s (a • A) = a • slotEmbed s A := by
  ext x y
  simp only [slotEmbed,Matrix.of_apply,Matrix.smul_apply]
  split <;> simp

theorem slotEmbed_star (s : Finset (Fin m)) (A : Sq (s → D)) :
    slotEmbed s Aᴴ = (slotEmbed s A)ᴴ := by
  ext x y
  have h : (∀ j ∉ s, x j = y j) ↔ ∀ j ∉ s, y j = x j :=
    ⟨fun p j h => (p j h).symm,fun p j h => (p j h).symm⟩
  simp only [slotEmbed,Matrix.of_apply,conjTranspose_apply,h]
  split <;> simp

theorem slotEmbed_one (s : Finset (Fin m)) :
    slotEmbed s (1:Sq (s → D)) = 1 := by
  ext x y
  simp only [slotEmbed,Matrix.of_apply,Matrix.one_apply]
  by_cases h : x = y
  · subst y; simp
  rw [ite_eq_right h]
  split
  · rename_i he
    apply ite_eq_right
    intro hx
    apply h
    funext j
    by_cases hj : j ∈ s
    · exact congrFun hx ⟨j,hj⟩
    exact he _ hj
  rfl

omit [DecidableEq D] in
def slotInsert (s : Finset (Fin m)) (x : Fin m → D) (y : s → D) : Fin m → D :=
  fun j => if h : j ∈ s then y ⟨j,h⟩ else x j

omit [DecidableEq D] in
theorem insert_restrict (s : Finset (Fin m)) (x : Fin m → D) (y : s → D) :
    (fun j : s => slotInsert s x y j.val) = y := by
  funext j
  simp [slotInsert,j.property]

omit [DecidableEq D] in
theorem insert_inj (s : Finset (Fin m)) (x : Fin m → D) :
    Function.Injective (slotInsert s x) := by
  intro y z h
  rw [← insert_restrict s x y,← insert_restrict s x z,h]

theorem slotEmbed_mul [Fintype D] (s : Finset (Fin m)) (A B : Sq (s → D)) :
    slotEmbed s (A*B) = slotEmbed s A * slotEmbed s B := by
  ext x y
  change (if ∀ j ∉ s, x j = y j then (A*B) (fun j => x j.val) (fun j => y j.val) else 0) = _
  rw [Matrix.mul_apply]
  split
  · rename_i h
    rw [Matrix.mul_apply]
    apply Fintype.sum_of_injective _ (insert_inj s x)
    · intro z hz
      have he : ¬∀ j ∉ s, x j = z j := by
        intro hh
        apply hz
        refine ⟨fun j => z j.val,?_⟩
        funext j
        by_cases hj : j ∈ s
        · simp [slotInsert,hj]
        simp [slotInsert,hj,hh j hj]
      simp [slotEmbed,he]
    intro z
    have h₁ : ∀ j ∉ s, x j = slotInsert s x z j := fun j hj => by simp [slotInsert,hj]
    have h₂ : ∀ j ∉ s, slotInsert s x z j = y j := fun j hj => by simp [slotInsert,hj,h j hj]
    simp only [slotEmbed,Matrix.of_apply,ite_eq_left h₁,ite_eq_left h₂,insert_restrict]
  rename_i h
  symm
  apply Finset.sum_eq_zero
  intro z _
  by_cases he : ∀ j ∉ s, x j = z j
  · have hy : ¬∀ j ∉ s, z j = y j := fun hh => h fun j hj => (he j hj).trans (hh j hj)
    simp [slotEmbed,hy]
  simp [slotEmbed,he]

end NonorthogonalBalancing
