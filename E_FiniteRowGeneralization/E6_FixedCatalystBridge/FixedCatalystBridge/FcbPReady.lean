import FcbPBoundary

namespace FixedCatalystBridge
open Matrix QuantumCommon QCert BlockDiagMemory CatalyticStructure
open scoped Kronecker ComplexOrder MatrixOrder

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D]
    {x : Fin 3 → I → ℂ} {y : Fin 3 → D → ℂ} {ζ : ℂ}

omit [Nonempty D] [DecidableEq I] in
theorem phase_test
    (hx : ∀ i, star (x i) ⬝ᵥ x i = 1) (hy : ∀ i, star (y i) ⬝ᵥ y i = 1)
    (hf : ∀ i j, i ≠ j → ‖star (x i) ⬝ᵥ x j‖ = 1/2)
    (hg : ∀ i j, i ≠ j → ‖star (y i) ⬝ᵥ y j‖ = 1/2) (n m : ℕ) :
    (∀ i j, ‖star (x i) ⬝ᵥ x j‖^n ≤ rootFidelity (vecProj (y i)) (vecProj (y j))^m)
      ↔ m ≤ n := by
  constructor
  · intro h
    have he := h 0 1
    rw [rootFidelity_vecProj,hf _ _ (by decide),hg _ _ (by decide)] at he
    by_contra! hn
    exact (pow_right_strictAnti₀ (by norm_num : (0:ℝ) < 1/2) (by norm_num) hn).not_ge he
  intro h i j
  rw [rootFidelity_vecProj]
  by_cases hij : i = j
  · simp [hij,hx,hy]
  rw [hf _ _ hij,hg _ _ hij]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem phase_prepared
    (hx : ∀ i, star (x i) ⬝ᵥ x i = 1) (hy : ∀ i, star (y i) ⬝ᵥ y i = 1)
    (h01 : star (x 0) ⬝ᵥ x 1 = 1/2) (h02 : star (x 0) ⬝ᵥ x 2 = 1/2)
    (h12 : star (x 1) ⬝ᵥ x 2 = 1/2) (k01 : star (y 0) ⬝ᵥ y 1 = 1/2)
    (k02 : star (y 0) ⬝ᵥ y 2 = 1/2) (k12 : star (y 1) ⬝ᵥ y 2 = ζ/2)
    (hz : ‖ζ‖ = 1) (n m : ℕ) :
    preparedBlocks (fun i => vecProj (x i)) (fun i => vecProj (y i)) n m ↔ m ≤ n := by
  have hf := phase_norm h01 h02 h12 norm_one
  have hg := phase_norm k01 k02 k12 hz
  have ha (i j) : 0 < ‖star (x i) ⬝ᵥ x j‖ := by
    by_cases h : i = j
    · rw [h,hx,norm_one]; exact one_pos
    rw [hf i j h]; norm_num
  exact (pure_source_iff hx (fun i => ray_state (hy i)) (Or.inr ha)).trans
    (phase_test hx hy hf hg n m)

theorem phase_one_tag
    (hx : ∀ i, star (x i) ⬝ᵥ x i = 1) (hy : ∀ i, star (y i) ⬝ᵥ y i = 1)
    (h01 : star (x 0) ⬝ᵥ x 1 = 1/2) (h02 : star (x 0) ⬝ᵥ x 2 = 1/2)
    (h12 : star (x 1) ⬝ᵥ x 2 = 1/2) (k01 : star (y 0) ⬝ᵥ y 1 = 1/2)
    (k02 : star (y 0) ⬝ᵥ y 2 = 1/2) (k12 : star (y 1) ⬝ᵥ y 2 = ζ/2)
    (hz : ‖ζ‖ = 1) :
    ∃ p : Fin 3 → Fin 3 × Fin 3 → ℝ, PairLaw p (1/4) ∧
      (∀ i, IsQuantumState (diagLaw (p i))) ∧
      Exact (fun i => tensorPowerMat (vecProj (x i)) 1) (fun i => diagLaw (p i)) ∧
      ∀ n m, fixedBlocks (fun i => vecProj (x i)) (fun i => vecProj (y i))
        (fun i => diagLaw (p i)) n m ↔ m ≤ n := by
  have hf := phase_norm h01 h02 h12 norm_one
  have hg := phase_norm k01 k02 k12 hz
  obtain ⟨p,hp⟩ := pair_law_many (T := Fin 3) (s := 1/4) (by norm_num) (by norm_num)
  have ha (i) := diagonal_state _ (hp.2.1 i) (hp.2.2.1 i)
  have he := tag_prepare (c := 1) hp hx (fun i j h => by rw [hf _ _ h]; norm_num)
  refine ⟨p,hp,ha,he,fun n m => ⟨fun h => ?_,fun h => ?_⟩⟩
  · exact (phase_prepared hx hy h01 h02 h12 k01 k02 k12 hz n m).mp
      ⟨_,_,_,_,ha,⟨1,one_pos,he⟩,h⟩
  exact tag_fixed hp hx (fun i => ray_state (hy i)) ((phase_test hx hy hf hg n m).mpr h)

end FixedCatalystBridge

