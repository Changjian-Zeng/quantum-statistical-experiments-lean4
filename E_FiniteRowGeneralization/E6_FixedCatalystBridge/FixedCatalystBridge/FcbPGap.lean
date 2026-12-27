import FcbPFactor

namespace FixedCatalystBridge
open Matrix QuantumCommon QCert BlockDiagMemory CatalyticStructure
open scoped Kronecker ComplexOrder MatrixOrder

theorem ray_gap {T I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Nonempty D] [Fintype T] [DecidableEq T] {x : T → I → ℂ} {y : T → D → ℂ}
    (hx : ∀ i, star (x i) ⬝ᵥ x i = 1) (hy : ∀ i, star (y i) ⬝ᵥ y i = 1)
    (h : ∀ i j, star (y i) ⬝ᵥ y j ≠ 0)
    {n m : ℕ} {p : T → T × T → ℝ} {s : ℝ} (hp : PairLaw p s)
    (hg : ∀ i j, i ≠ j → ‖star (x i) ⬝ᵥ x j‖ ^ n / ‖star (y i) ⬝ᵥ y j‖ ^ m ≤ 2*s) :
    plainBlocks (fun i => vecProj (x i)) (fun i => vecProj (y i)) n m := by
  let G i j := (star (x i) ⬝ᵥ x j)^n / (star (y i) ⬝ᵥ y j)^m
  have hd (i) : G i i = 1 := by simp [G,hx,hy]
  have he (i j) : star (G i j) = G j i := by
    unfold G
    rw [star_div₀,star_pow,star_pow,← star_dotProduct,← star_dotProduct]
  have hb (i j) (hi : i ≠ j) : ‖G i j‖ ≤ 2*s := by
    rw [show G i j = _ / _ from rfl,norm_div,norm_pow,norm_pow]
    exact hg i j hi
  obtain ⟨z,_,hz⟩ := pair_vectors hp hd he hb
  let a (i : T) (e : (T × T) × Fin 2) := z i e.1 e.2
  have ha (i j : T) : star (a i) ⬝ᵥ a j = G i j := by
    rw [dotProduct,Fintype.sum_prod_type]
    exact hz i j
  refine (ray_blocks_iff hx hy n m).mpr ⟨_,_,a,fun i => (ha i i).trans (hd _),fun i j => ?_⟩
  rw [ha]
  exact mul_div_cancel₀ _ (pow_ne_zero m (h i j))

theorem phase_norm {D : Type} [Fintype D] {y : Fin 3 → D → ℂ} {ζ : ℂ}
    (h01 : star (y 0) ⬝ᵥ y 1 = 1/2) (h02 : star (y 0) ⬝ᵥ y 2 = 1/2)
    (h12 : star (y 1) ⬝ᵥ y 2 = ζ/2) (hz : ‖ζ‖ = 1) :
    ∀ i j, i ≠ j → ‖star (y i) ⬝ᵥ y j‖ = 1/2 := by
  have g01 : ‖star (y 0) ⬝ᵥ y 1‖ = 1/2 := by rw [h01,norm_div,norm_one,Complex.norm_ofNat]
  have g02 : ‖star (y 0) ⬝ᵥ y 2‖ = 1/2 := by rw [h02,norm_div,norm_one,Complex.norm_ofNat]
  have g12 : ‖star (y 1) ⬝ᵥ y 2‖ = 1/2 := by rw [h12,norm_div,hz,Complex.norm_ofNat]
  intro i j h
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · exact g01
  · exact g02
  · rw [star_dotProduct,norm_star]; exact g01
  · exact (h rfl).elim
  · exact g12
  · rw [star_dotProduct,norm_star]; exact g02
  · rw [star_dotProduct,norm_star]; exact g12
  exact (h rfl).elim

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D]
    {x : Fin 3 → I → ℂ} {y : Fin 3 → D → ℂ} {ζ : ℂ}

theorem phase_strict
    (hx : ∀ i, star (x i) ⬝ᵥ x i = 1) (hy : ∀ i, star (y i) ⬝ᵥ y i = 1)
    (hf : ∀ i j, i ≠ j → ‖star (x i) ⬝ᵥ x j‖ = 1/2)
    (hg : ∀ i j, i ≠ j → ‖star (y i) ⬝ᵥ y j‖ = 1/2)
    {n m : ℕ} (hm : m < n) :
    plainBlocks (fun i => vecProj (x i)) (fun i => vecProj (y i)) n m := by
  have hn (i j) : star (y i) ⬝ᵥ y j ≠ 0 := by
    by_cases h : i = j
    · rw [h,hy]; norm_num
    apply norm_ne_zero_iff.mp
    rw [hg i j h]
    norm_num
  obtain ⟨p,hp⟩ := pair_law_many (T := Fin 3) (s := 1/4) (by norm_num) (by norm_num)
  refine ray_gap hx hy hn hp (fun i j h => ?_)
  rw [hf i j h,hg i j h,div_le_iff₀ (by positivity),show 2 * (1/4:ℝ) = 1/2 by norm_num,
    mul_comm,← pow_succ]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hm

end FixedCatalystBridge

