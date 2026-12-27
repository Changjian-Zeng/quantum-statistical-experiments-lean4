import FcbPLaw

namespace FixedCatalystBridge
open Matrix QuantumCommon QCert BlockDiagMemory CatalyticStructure
open scoped Kronecker ComplexOrder MatrixOrder

variable {T : Type} [Fintype T] [DecidableEq T] {s : ℝ} {p : T → T × T → ℝ}

theorem pair_vectors (hp : PairLaw p s) {G : T → T → ℂ}
    (hd : ∀ i, G i i = 1) (he : ∀ i j, star (G i j) = G j i)
    (hb : ∀ i j, i ≠ j → ‖G i j‖ ≤ 2*s) :
    ∃ z : T → T × T → Fin 2 → ℂ, (∀ i e, star (z i e) ⬝ᵥ z i e = (p i e : ℂ)) ∧
      ∀ i j, ∑ e, star (z i e) ⬝ᵥ z j e = G i j := by
  obtain ⟨hs,hp,ht,hn,hw⟩ := hp
  let g (e : T × T) := if e.1 = e.2 then (0 : ℂ) else G e.1 e.2
  have hg (e : T × T) : ‖g e‖ ≤ 2*s := by
    unfold g
    split
    · rw [norm_zero]; positivity
    exact hb _ _ ‹_›
  choose a b ha hc heq using fun e => ray_scale (hg e)
  let u (i : T) (e : T × T) := if i = e.1 then a e else b e
  let z (i : T) (e : T × T) := (Real.sqrt (p i e) : ℂ) • u i e
  have hz (i j : T) (e : T × T) : star (z i e) ⬝ᵥ z j e =
      (Real.sqrt (p i e) * Real.sqrt (p j e) : ℝ) * (star (u i e) ⬝ᵥ u j e : ℂ) := by
    unfold z
    rw [star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      Complex.star_def,Complex.conj_ofReal,Complex.ofReal_mul,mul_assoc]
  have hn' (i : T) (e : T × T) : star (z i e) ⬝ᵥ z i e = (p i e : ℂ) := by
    rw [hz,Real.mul_self_sqrt (hp _ _)]
    unfold u
    split <;> simp [ha,hc]
  have ha' (i j : T) (h : i ≠ j) : star (z i (i,j)) ⬝ᵥ z j (i,j) = G i j / 2 := by
    rw [hz,hw i (i,j) h (Or.inl rfl),hw j (i,j) h (Or.inr rfl),Real.mul_self_sqrt hs.le]
    have e := heq (i,j)
    simp only [g,h,ite_false,Complex.ofReal_mul,Complex.ofReal_ofNat] at e
    simp only [u,h.symm,ite_true,ite_false]
    linear_combination e / 2
  refine ⟨z,hn',?_⟩
  intro i j
  by_cases h : i = j
  · subst j
    simp only [hn',← Complex.ofReal_sum,ht,hd,Complex.ofReal_one]
  have hne : (i,j) ≠ (j,i) := fun e => h (congrArg Prod.fst e)
  have he' : star (z i (j,i)) ⬝ᵥ z j (j,i) = G i j / 2 := by
    rw [star_dotProduct,ha' j i (Ne.symm h),star_div₀,he]
    simp
  rw [← Finset.sum_subset (Finset.subset_univ ({(i,j),(j,i)} : Finset (T × T)))
    (f := fun e => star (z i e) ⬝ᵥ z j e) ?_,Finset.sum_pair hne,ha' i j h,he',add_halves]
  rintro ⟨a,c⟩ _ hnot
  have hz' : ∀ k, k ≠ a → k ≠ c → z k (a,c) = 0 := by
    intro k h₀ h₁
    simp [z,hn k (a,c) h₀ h₁]
  have hzero : z i (a,c) = 0 ∨ z j (a,c) = 0 := by
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hnot
    by_cases hai : i = a
    · right; exact hz' _ (by grind) (by grind)
    by_cases hci : i = c
    · right; exact hz' _ (by grind) (by grind)
    exact Or.inl (hz' _ hai hci)
  rcases hzero with hj|hj <;> simp [hj]

end FixedCatalystBridge

