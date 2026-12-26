import QuantumSpectral.StrongDimension
import Mathlib.Data.Sym.Card

noncomputable section

namespace QuantumSpectral
open ZeroInterDuality

variable {m n : ℕ}

private def pairedLetters (x y : Fin n → Fin m) : Sym (Fin m × Fin m) n :=
  ⟨Finset.univ.val.map (fun t => (x t, y t)), by simp⟩

private theorem jointType_eq_of_pairedLetters_eq {x y u v : Fin n → Fin m}
    (h : pairedLetters x y = pairedLetters u v) : jointType x y = jointType u v := by
  funext a
  apply Fin.ext
  have e := congrArg (fun z : Sym (Fin m × Fin m) n => z.val.count a) h
  simp only [pairedLetters, Multiset.count_map, eq_comm (a := a)] at e
  exact e

/-- A permutation invariant matrix is determined by one entry per multiset of
paired letters. The multiplicities sum to the block length. -/
theorem symmetric_degree (W : Submodule ℂ (Space (m^n)))
    (hw : ∀ X ∈ W, X ∈ symSubalg m n) :
    Module.finrank ℂ W ≤ Nat.multichoose (m^2) n := by
  classical
  let H := Sym (Fin m × Fin m) n
  let τ (i j : Fin (m^n)) := pairedLetters (tupleEquivPow m n i) (tupleEquivPow m n j)
  let L : (H → ℂ) →ₗ[ℂ] Space (m^n) :=
    { toFun := fun u => Matrix.of fun i j => u (τ i j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have le : W ≤ LinearMap.range L := by
    intro X hX
    let u (h : H) := if e : ∃ i j, τ i j = h then X e.choose e.choose_spec.choose else 0
    refine ⟨u, ?_⟩
    ext i j
    have e : ∃ i' j', τ i' j' = τ i j := ⟨i, j, rfl⟩
    change u (τ i j) = X i j
    rw [show u (τ i j) = X e.choose e.choose_spec.choose from dite_eq_left e]
    have eq := symSubalg_eq_of_jointType_eq (hw X hX)
      (jointType_eq_of_pairedLetters_eq e.choose_spec.choose_spec)
    simpa only [Equiv.symm_apply_apply] using eq
  refine (Submodule.finrank_mono le).trans (L.finrank_range_le.trans_eq ?_)
  rw [Module.finrank_pi (R := ℂ)]
  dsimp [H]
  rw [Sym.card_sym_eq_multichoose, Fintype.card_prod, Fintype.card_fin, pow_two]

/-- The tensor powers of any matrix family span at most the number of
degree n monomials in the matrix entries. -/
theorem word_degree (T : Set (Space m)) (n : ℕ) :
    Module.finrank ℂ (wordSpan T n) ≤ Nat.multichoose (m^2) n := by
  apply symmetric_degree
  intro X hX
  have hs := isUnitalStarSubalg_symSubalg m n
  unfold wordSpan at hX
  induction hX using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨Y, rfl⟩ := h
    exact matTensorPow_mem_symSubalg Y.val n
  | zero => exact hs.zero_mem
  | add _ _ _ _ ha hb => exact hs.add_mem ha hb
  | smul c _ _ ha => exact hs.smul_mem c ha

end QuantumSpectral
