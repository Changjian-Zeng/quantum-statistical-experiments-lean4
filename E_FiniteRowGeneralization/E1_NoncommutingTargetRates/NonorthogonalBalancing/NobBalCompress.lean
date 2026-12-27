import NobBalCone

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]

omit [Fintype X] in
theorem bal_rect_gram {K : Type} [Fintype K] (P : I → Matrix Y X ℂ) (A : Matrix K I ℂ) :
    (∑ k, (∑ j, A k j • P j)ᴴ * (∑ j, A k j • P j)) = balPair P P (Aᴴ * A) := by
  simp only [balPair,Matrix.conjTranspose_sum,conjTranspose_smul]
  simp only [Matrix.sum_mul]
  simp only [Matrix.mul_sum]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.mul_apply,
    conjTranspose_apply,Finset.sum_smul, mul_comm (A _ _) (star (A _ _))]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

theorem bal_compress (S : Submodule ℂ (Matrix Y X ℂ)) (W : I → Matrix Y X ℂ)
    (hw : ∀ i, W i ∈ S) {n : ℕ} (hn : Module.finrank ℂ S ≤ n) :
    ∃ V : Fin n → Matrix Y X ℂ, (∑ j, (V j)ᴴ * V j) = (∑ i, (W i)ᴴ * W i) ∧
      ∀ j, V j ∈ S := by
  classical
  let F := Module.finBasis ℂ S
  let U (j : Fin (Module.finrank ℂ S)) := (F j).val
  let A : Matrix I (Fin (Module.finrank ℂ S)) ℂ :=
    Matrix.of fun i j => F.repr ⟨W i,hw i⟩ j
  have hs (i : I) : (∑ j, A i j • U j) = W i := by
    have h := congrArg Subtype.val (F.sum_repr ⟨W i,hw i⟩)
    simpa only [A,U,Matrix.of_apply,Submodule.coe_sum,Submodule.coe_smul_of_tower] using h
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (posSemidef_conjTranspose_mul_self A).nonneg
  change Aᴴ * A = Bᴴ * B at hB
  let T := balMix B U
  let e := Fin.castLEEmb hn
  let V : Fin n → Matrix Y X ℂ := fun k =>
    if h : k ∈ Set.range e then T h.choose else 0
  have hv (j) : V (e j) = T j := by
    unfold V
    split
    · rename_i h
      exact congrArg T (e.injective h.choose_spec)
    exact False.elim (by rename_i h; exact h ⟨j,rfl⟩)
  refine ⟨V,?_,?_⟩
  · have a := bal_rect_gram U A
    simp_rw [hs,hB] at a
    rw [a,← bal_mix_gram]
    symm
    apply Fintype.sum_of_injective e e.injective
    · intro i hi
      have h0 : V i = 0 := dite_eq_right hi
      rw [h0,conjTranspose_zero,Matrix.zero_mul]
    intro i
    rw [hv]
  intro i
  unfold V
  split
  · exact bal_mix_mem S B U (fun j => (F j).property) _
  exact S.zero_mem

end NonorthogonalBalancing
