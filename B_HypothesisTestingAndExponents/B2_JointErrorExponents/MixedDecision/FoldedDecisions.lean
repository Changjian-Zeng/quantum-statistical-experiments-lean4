import DecisionEquivalence

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder

variable {I H K : Type} [Fintype I] [LinearOrder I] [Fintype H] [DecidableEq H]
  [Fintype K] [DecidableEq K]

structure WordFold (d n : ℕ) where
  size : ℕ
  positive : 0 < size
  bound : size ≤ (n+1)^(d^2)
  forward : CPTPMap (Fin n → Fin d) (Fin size)
  backward : CPTPMap (Fin size) (Fin n → Fin d)
  inverse : ∀ X : Mat (Fin d), backward.apply (forward.apply (tensorPowerMat X n)) =
    tensorPowerMat X n

variable {d n : ℕ}

theorem fold_exists (hd : 0 < d) (n : ℕ) : Nonempty (WordFold d n) := by
  obtain ⟨D,P,R,hp,hb,hi⟩ := word_channel d n hd
  exact ⟨⟨D,hp,hb,P,R,hi⟩⟩

def foldedRows (C : WordFold d n) (X : I → Mat (Fin d)) :=
  fun i => C.forward.apply (copies X n i)

omit [Fintype I] [LinearOrder I] in
theorem folded_states (C : WordFold d n) {X : I → Mat (Fin d)}
    (hx : ∀ i, IsQuantumState (X i)) (i : I) : IsQuantumState (foldedRows C X i) :=
  C.forward.apply_isQuantumState (tensorPowerMat_isQuantumState (hx i) n)

theorem folded_decisions (C : WordFold d n) (X : I → Mat (Fin d)) :
    Set.range (error (copies X n)) = Set.range (error (foldedRows C X)) ∧
    (∀ e, Set.range (edgeError (copies X n) e) = Set.range (edgeError (foldedRows C X) e)) ∧
    Set.range (aggregate (copies X n)) = Set.range (aggregate (foldedRows C X)) ∧
    (∀ f, optimum f (error (copies X n)) = optimum f (error (foldedRows C X))) ∧
    (∀ w, pairSum (copies X n) w = pairSum (foldedRows C X) w) :=
  decision_preservation (P := C.forward) (R := C.backward) (fun _ => rfl)
    (fun i => C.inverse (X i))

theorem folded_additivity (C : WordFold d n) {X : I → Mat (Fin d)}
    (hx : ∀ i, IsQuantumState (X i)) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hc : 2 ≤ Fintype.card I) {t : ℝ} (ht : 0 < t)
    (he : deviation (retainedGram (folded_states C hx) w t) < 1/4) :
    |optimum (weighted w) (error (copies X n)) - pairSum (copies X n) w| ≤
      17*deviation (retainedGram (folded_states C hx) w t) *
        gramSum (retainedGram (folded_states C hx) w t)
          (sourceMass (rowLevels (folded_states C hx) w) t) +
      ((Fintype.card I : ℝ)-1) * ((Fintype.card I : ℝ) * ((n : ℝ)+1)^(d^2) * t) := by
  obtain ⟨_,_,_,h1,h2⟩ := folded_decisions C X
  rw [h1,h2]
  refine (spectral_additivity (folded_states C hx) w hw hc ht he).trans ?_
  have hb : (Fintype.card (Fin C.size) : ℝ) ≤ ((n : ℝ)+1)^(d^2) := by
    rw [Fintype.card_fin]
    exact_mod_cast C.bound
  have hm : 0 ≤ (Fintype.card I : ℝ)-1 :=
    sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ Fintype.card I by omega))
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)) ht.le) hm)

end MultipleDecisions
