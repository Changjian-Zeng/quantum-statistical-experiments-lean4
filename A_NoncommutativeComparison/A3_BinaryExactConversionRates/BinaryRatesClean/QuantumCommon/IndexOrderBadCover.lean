import QuantumCommon.IndexOrderBad
import QuantumCommon.IndexOrderBitCover

/-! If a set of labels is contained in no member of a cover, hide a parity
constraint on that set. Every local map also preserves the uniform filler. -/

namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 650000

variable {σ τ E : Type} [Fintype σ] [DecidableEq σ] {T S : Set τ}

theorem indexBit_permutation (t : ℝ) (k : Option σ) :
    ∃ p : Equiv.Perm (σ → Bool), Function.Involutive p ∧
      ∀ i, i ≠ k → (indexBitX t i).submatrix p p = indexBitY t i := by
  have hh : ∃ p : Equiv.Perm (σ → Bool), Function.Involutive p ∧
      ∀ i, i ≠ k → ∀ x, indexBitP t i (p x) = indexBitQ t i x := by
    cases k with
    | none => exact ⟨Equiv.refl _,fun _ => rfl,indexBit_omit_law t none⟩
    | some j => exact ⟨indexBitFlip j,indexBitFlip_inv j,indexBit_omit_law t (some j)⟩
  obtain ⟨p,hp,h⟩ := hh
  refine ⟨p,hp,fun i hi => ?_⟩
  rw [indexBitX,indexBitY,diagLaw,diagLaw,submatrix_diagonal_equiv]
  exact congrArg diagonal (funext fun x => congrArg Complex.ofReal (h i hi x))

theorem indexBad_permutation (e : Option σ ≃ T) (hs : ¬ T ⊆ S) (t : ℝ) :
    ∃ p : Equiv.Perm (σ → Bool), Function.Involutive p ∧
      ∀ i ∈ S, (indexBadX e t i).submatrix p p = indexBadY e t i := by
  obtain ⟨j,hj,hj'⟩ := Set.not_subset.mp hs
  obtain ⟨p,hp,h⟩ := indexBit_permutation t (e.symm ⟨j,hj⟩)
  refine ⟨p,hp,fun i hi => ?_⟩
  by_cases hit : i ∈ T
  · have hn : e.symm ⟨i,hit⟩ ≠ e.symm ⟨j,hj⟩ := by
      intro he
      have hij : i = j := congrArg Subtype.val (e.symm.injective he)
      exact hj' (hij ▸ hi)
    simpa only [indexBadX,indexBadY,dite_eq_left hit] using h _ hn
  · simpa [indexBadX,indexBadY,hit] using indexBadUniform_perm p

theorem indexBad_exact (e : Option σ ≃ T) (hs : ¬ T ⊆ S) (t : ℝ) :
    Exact (fun i : S => indexBadX e t i.val) (fun i : S => indexBadY e t i.val) ∧
    Exact (fun i : S => indexBadY e t i.val) (fun i : S => indexBadX e t i.val) := by
  obtain ⟨p,hp,h⟩ := indexBad_permutation e hs t
  let U := relabel (Equiv.refl _) p (CPTPMap.id (σ → Bool))
  have hu (A : Matrix (σ → Bool) (σ → Bool) ℂ) : U.apply A = A.submatrix p p := by
    simpa [U] using relabel_apply (Equiv.refl _) p (CPTPMap.id _) A
  refine ⟨⟨U,fun i => (hu _).trans (h i.val i.property)⟩,⟨U,fun i => ?_⟩⟩
  dsimp only
  rw [hu,← h i.val i.property]
  ext x y
  simp only [submatrix_apply]
  rw [hp x,hp y]

theorem indexBad_across (e : Option σ ≃ T) [Fintype E] {R : E → Set τ}
    (hc : ∀ i, ∃ a, i ∈ R a) (hb : ∀ a, ¬ T ⊆ R a) (t : ℝ) (n : ℕ) :
    indexAcross R (indexBadX e t) (indexBadY e t) n n ∧
    indexAcross R (indexBadY e t) (indexBadX e t) n n :=
  ⟨indexAcross_assemble hc fun a => Or.inl (exact_power (indexBad_exact e (hb a) t).1 n),
   indexAcross_assemble hc fun a => Or.inl (exact_power (indexBad_exact e (hb a) t).2 n)⟩

theorem indexBad_rates (e : Option σ ≃ T) [Fintype E] {R : E → Set τ}
    (hc : ∀ i, ∃ a, i ∈ R a) (hb : ∀ a, ¬ T ⊆ R a) (t : ℝ) :
    (1:ℝ) ∈ eventualRates (indexAcross R (indexBadX e t) (indexBadY e t)) ∧
    (1:ℝ) ∈ eventualRates (indexAcross R (indexBadY e t) (indexBadX e t)) := by
  refine ⟨⟨zero_le_one,0,fun n _ => ?_⟩,⟨zero_le_one,0,fun n _ => ?_⟩⟩
  · simpa using (indexBad_across e hc hb t n).1
  · simpa using (indexBad_across e hc hb t n).2

end QuantumCommon
