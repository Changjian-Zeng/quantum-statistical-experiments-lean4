import NobDegBase

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

lemma slot_weighted (m g : ℕ) (f : ℕ → ℕ) :
    ∑ j : SlotSets m g, f j.val.card =
      ∑ j ∈ range (g+1), Nat.choose m j * f j := by
  let s := (univ : Finset (Finset (Fin m))).filter (fun a => a.card ≤ g)
  have hs : ∀ a : Finset (Fin m), a ∈ s ↔ a.card ≤ g := by simp [s]
  have hp := Finset.sum_powerset_apply_card
    (fun k => if k ≤ g then f k else 0) (x := (univ : Finset (Fin m)))
  rw [powerset_univ, card_univ, Fintype.card_fin] at hp
  calc
    _ = ∑ a ∈ s, f a.card :=
      (Finset.sum_subtype s hs (fun a => f a.card)).symm
    _ = ∑ j ∈ range (m+1), Nat.choose m j • (if j ≤ g then f j else 0) := by
      dsimp [s]
      rw [Finset.sum_filter]
      exact hp
    _ = ∑ j ∈ (range (m+1)).filter (· ≤ g), Nat.choose m j * f j := by
      simp [Finset.sum_filter, mul_ite]
    _ = _ := by
      apply Finset.sum_subset
      · intro j hj
        simp only [mem_filter, mem_range] at hj ⊢
        omega
      · intro j hj hn
        simp only [mem_filter, mem_range] at hj hn
        rw [Nat.choose_eq_zero_of_lt (show m < j by omega), zero_mul]

theorem mask_card (m g : ℕ) :
    Fintype.card (SlotSets m (2*g)) = maskCount m g := by
  simpa [maskCount] using slot_weighted m (2*g) (fun _ => 1)

theorem slot_sum (m g d : ℕ) :
    ∑ j : SlotSets m g, d^(2*j.val.card) = slotCount m g d :=
  slot_weighted m g (fun j => d^(2*j))

theorem degree_finrank (D : Type) [Fintype D] [DecidableEq D] (m g : ℕ) :
    Module.finrank ℂ (degreeSpace D m g) ≤ slotCount m g (Fintype.card D) := by
  let V := ∀ j : SlotSets m g, Sq (j.val → D)
  let F : V →ₗ[ℂ] Sq (Fin m → D) := {
    toFun := fun A => ∑ j, slotEmbed j.val (A j)
    map_add' := by
      intro A B
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ext x y
      simp [slotEmbed, apply_ite₂]
      intro _
      rfl
    map_smul' := by
      intro c A
      rw [RingHom.id_apply, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ext x y
      simp [slotEmbed, mul_ite]
      rfl
  }
  have hF : degreeSpace D m g ≤ LinearMap.range F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, hs, A, rfl⟩
    let j : SlotSets m g := ⟨s, hs⟩
    refine ⟨Pi.single j A, ?_⟩
    change ∑ k : SlotSets m g, slotEmbed k.val ((Pi.single j A : V) k) = _
    rw [Finset.sum_eq_single j]
    · rw [Pi.single_eq_same]
    · intro k _ hk
      rw [Pi.single_eq_of_ne hk]
      ext x y
      simp [slotEmbed]
    · simp
  refine (Submodule.finrank_mono hF).trans (F.finrank_range_le.trans ?_)
  dsimp [V]
  rw [Module.finrank_pi_fintype, ← slot_sum]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro j _
  simp [Sq, Module.finrank_matrix, two_mul, pow_add]

end NonorthogonalBalancing
