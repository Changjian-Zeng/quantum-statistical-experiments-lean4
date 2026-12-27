import SpcSingular

namespace SupportCompletion
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D T : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype T] [DecidableEq T] [Nonempty T]

theorem side_decomposition (P Y : T → Sq D) (hp : ∀ i, P i * P i = P i)
    (hy : ∀ i, P i * Y i = Y i) :
    ∃ (N : ℕ) (c : Fin N → ℂ) (u v : Fin N → (Fin (2*Fintype.card T) → D) → ℂ)
        (a b : Fin N → D → ℂ),
      (∑ j, c j • vecMulVec (u j) (star (v j))) = 1 ∧
      (∀ j, 0 < c j ∧ star (u j) ⬝ᵥ u j = 1 ∧ star (v j) ⬝ᵥ v j = 1 ∧
        star (a j) ⬝ᵥ a j = 1 ∧ star (b j) ⬝ᵥ b j = 1 ∧ 0 < star (a j) ⬝ᵥ b j) ∧
      (∀ j i, star (u j) ᵥ* Tens (2*Fintype.card T) (Y i) = 0 ∨ P i *ᵥ a j = a j) ∧
       ∀ j i, star (v j) ᵥ* Tens (2*Fintype.card T) (Y i) = 0 ∨ P i *ᵥ b j = b j := by
  classical
  obtain ⟨U₀,V₀,x,y,hs₀,hxy,hu,hv⟩ := side_pairs P Y hp hy
  choose U V d hd _ _ hl hr using fun j => singular_pair (U₀ j) (V₀ j)
  have hs : ∑ j, (U j)ᴴ * V j = 1 := by simp only [hd,hs₀]
  choose a b ha hb hab hax hby using fun j => unit_overlap (x j) (y j) (hxy j)
  let B := Fin (2*Fintype.card T) → D
  let G := Pairs T × B
  let f (r : G) := star ((U r.1).row r.2)
  let g (r : G) := star ((V r.1).row r.2)
  let w (r : G) := vecMulVec (f r) (star (g r))
  have he : ∑ r, w r = 1 := by
    simpa only [w,f,g,star_star] using row_split U V hs
  let ok (r : G) := f r ≠ 0 ∧ g r ≠ 0
  let J := {r : G // ok r}
  have hm : ∑ j : J, w j.val = 1 := by
    rw [← Fintype.sum_subtype_add_sum_subtype ok w] at he
    have hz : ∑ j : {r : G // ¬ok r}, w j.val = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have hj := j.property
      by_cases hf : f j.val = 0
      · simp [w,hf]
      have hg : g j.val = 0 := Classical.byContradiction fun h => hj ⟨hf,h⟩
      simp [w,hg]
    rwa [hz,add_zero] at he
  let e := (Fintype.equivFin J).symm
  let r (j : Fin (Fintype.card J)) := (e j).val
  choose s sh _ su using fun j => unit_scale (f (r j)) (e j).property.1
  choose t th ts tu using fun j => unit_scale (g (r j)) (e j).property.2
  refine ⟨_,fun j => (s j * t j)⁻¹,fun j => s j • f (r j),fun j => t j • g (r j),
    fun j => a (r j).1,fun j => b (r j).1,?_,fun j => ⟨inv_pos.mpr (mul_pos (sh j) (th j)),
    su j,tu j,ha _,hb _,hab _⟩,?_,?_⟩
  · refine Eq.trans (Finset.sum_congr rfl (fun j _ =>
      rank_term (f (r j)) (g (r j)) _ _ (sh j) (th j) (ts j))) ?_
    exact (e.sum_comp (fun j => w j.val)).trans hm
  · intro j i
    exact (hu (r j).1 i).imp (fun h => row_unit _ _ _ _ (hl _ _ h)) (hax _ _)
  · intro j i
    refine (hv (r j).1 i).imp ?_ (hby _ _)
    intro h
    unfold g
    rw [star_smul,star_star,smul_vecMul,hr _ _ _ h (e j).property.1,smul_zero]

end SupportCompletion
