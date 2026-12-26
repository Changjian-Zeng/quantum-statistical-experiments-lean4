import QuantumCommon.PairWindow

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

variable [Fintype F] [DecidableEq F] {I : Type} [Fintype I]
    {x y a b v z : Fin d → F → ℂ} {p q : Fin d → ℝ}
    {τ : ℝ} {s : Fin d → Fin d → ℝ} {D : Matrix (Fin d) (Fin d) ℂ}
    [DecidableRel (weakPrefix x y τ)]
    (g : PairData x y a b v z p q τ s D)
    (M : I → Matrix F F ℂ) (hm : ∀ l, (M l).PosSemidef) (hs : ∑ l, M l = 1)

theorem trivial_readout (I : Type) [Fintype I] :
    ∃ V : Matrix (I ⊕ Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 := by
  let V : Matrix (I ⊕ Fin 2) (Fin 2) ℂ := Matrix.of (Sum.elim 0 (1 : Matrix (Fin 2) (Fin 2) ℂ))
  refine ⟨V,?_⟩
  ext i j
  have h₁ (a : I) (k : Fin 2) : V (.inl a) k = 0 := rfl
  have h₂ (a k : Fin 2) : V (.inr a) k = (1 : Matrix (Fin 2) (Fin 2) ℂ) a k := rfl
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  simp only [conjTranspose_apply,h₁,h₂,star_zero,zero_mul,Finset.sum_const_zero,zero_add]
  change ((1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (1 : Matrix (Fin 2) (Fin 2) ℂ)) i j = _
  rw [conjTranspose_one,Matrix.one_mul]

include g hm hs in
theorem pair_family :
    let K := weakBranch a b (weakPrefix x y τ) s D
    ∃ V : Fin d → Fin d → Matrix (I ⊕ Fin 2) (Fin 2) ℂ, (∀ i j, (V i j)ᴴ * V i j = 1) ∧
      ∀ i j, weakPrefix x y τ i j → ∀ u, 0 ≤ u →
        readoutRisk (branchLaw x p (V i j * K i j)) (branchLaw y q (V i j * K i j)) u ≤
        512*d * readoutRisk (fun l => p i * readoutLaw M (v i) l)
          (fun l => q j * readoutLaw M (z j) l) u +
        (49152*d*readoutRisk (testRow M (spectralState x p)) (testRow M (spectralState y q)) u)*s i j := by
  intro K
  have h (i j : Fin d) : ∃ T : Matrix (I ⊕ Fin 2) (Fin 2) ℂ, Tᴴ * T = 1 ∧
      (weakPrefix x y τ i j → ∀ u, 0 ≤ u →
        readoutRisk (branchLaw x p (T * K i j)) (branchLaw y q (T * K i j)) u ≤
        512*d * readoutRisk (fun l => p i * readoutLaw M (v i) l)
          (fun l => q j * readoutLaw M (z j) l) u +
        (49152*d*readoutRisk (testRow M (spectralState x p)) (testRow M (spectralState y q)) u)*s i j) := by
    by_cases hw : weakPrefix x y τ i j
    · obtain ⟨V,hV,he⟩ := pair_window g M i j hw hm hs
      exact ⟨V,hV,fun _ => he⟩
    · obtain ⟨V,hV⟩ := trivial_readout I
      exact ⟨V,hV,fun h' => (hw h').elim⟩
  choose V hv he using h
  exact ⟨V,hv,he⟩

end QuantumCommon
