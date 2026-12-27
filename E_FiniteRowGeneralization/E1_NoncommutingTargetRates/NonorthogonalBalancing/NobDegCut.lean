import NobDegLaw

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D : Type} [DecidableEq D] {m : ℕ}

def slotSlice (s : Finset (Fin m)) (z : D) (A : Sq (Fin m → D)) : Sq (s → D) :=
  A.submatrix (slotInsert s (fun _ => z)) (slotInsert s (fun _ => z))

def slotCut (s : Finset (Fin m)) (z : D) (A : Sq (Fin m → D)) : Sq (Fin m → D) :=
  slotEmbed s (slotSlice s z A)

omit [DecidableEq D] in
def masked (s : Finset (Fin m)) (z : D) (x : Fin m → D) (j : Fin m) : D :=
  if j ∈ s then x j else z

theorem slotCut_apply (s : Finset (Fin m)) (z : D) (A : Sq (Fin m → D)) (x y : Fin m → D) :
    slotCut s z A x y = if ∀ j ∉ s, x j = y j then A (masked s z x) (masked s z y) else 0 := by
  have hm (w : Fin m → D) :
      slotInsert s (fun _ => z) (fun j => w j.val) = masked s z w := by
    funext j
    by_cases hj : j ∈ s <;> simp [slotInsert,masked,hj]
  simp only [slotCut,slotEmbed,slotSlice,Matrix.of_apply,submatrix_apply,hm]

theorem slotCut_univ (z : D) (A : Sq (Fin m → D)) : slotCut univ z A = A := by
  ext x y
  rw [slotCut_apply]
  have hm (w : Fin m → D) : masked univ z w = w := by funext j; simp [masked]
  simp [hm]

theorem slotCut_inter (s t : Finset (Fin m)) (z : D) (A : Sq (Fin m → D)) :
    slotCut s z (slotCut t z A) = slotCut (s ∩ t) z A := by
  ext x y
  have hm (x : Fin m → D) : masked t z (masked s z x) = masked (s ∩ t) z x := by
    funext j
    by_cases hs : j ∈ s <;> by_cases ht : j ∈ t <;> simp [masked,hs,ht]
  rw [slotCut_apply,slotCut_apply,slotCut_apply,hm,hm]
  by_cases hst : ∀ j ∉ s ∩ t, x j = y j
  · have hs : ∀ j ∉ s, x j = y j := fun j hj => hst j (by simp [hj])
    have ht : ∀ j ∉ t, masked s z x j = masked s z y j := by
      intro j hj
      simp [masked,hst j (by simp [hj])]
    rw [ite_eq_left hs,ite_eq_left ht,ite_eq_left hst]
  rw [ite_eq_right hst]
  split
  · rename_i hs
    apply ite_eq_right
    intro ht
    apply hst
    intro j hj
    by_cases h : j ∈ s
    · have hh := ht j (by simpa [h] using hj)
      simpa [masked,h] using hh
    exact hs j h
  rfl

theorem slotCut_fix {s t : Finset (Fin m)} (z : D) (h : s ⊆ t) (A : Sq (s → D)) :
    slotCut t z (slotEmbed s A) = slotEmbed s A := by
  ext x y
  rw [slotCut_apply]
  simp only [slotEmbed,Matrix.of_apply]
  have hm (x : Fin m → D) : (fun j : s => masked t z x j.val) = fun j => x j.val := by
    funext j
    simp [masked,h j.property]
  rw [hm,hm]
  split
  · rename_i ht
    have he : (∀ j ∉ s, masked t z x j = masked t z y j) ↔ (∀ j ∉ s, x j = y j) := by
      constructor
      · intro hu j hj
        by_cases hh : j ∈ t
        · simpa [masked,hh] using hu j hj
        exact ht j hh
      intro hu j hj
      simp [masked,hu j hj]
    simp only [he]
  rename_i ht
  symm
  exact ite_eq_right (fun he => ht fun j hj => he j fun hh => hj (h hh))

end NonorthogonalBalancing
