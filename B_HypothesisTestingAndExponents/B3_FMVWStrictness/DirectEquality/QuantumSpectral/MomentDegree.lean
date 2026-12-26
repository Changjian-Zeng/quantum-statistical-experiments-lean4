import QuantumSpectral.SphereSpan
import QuantumSpectral.WordDegree
import Mathlib.Data.Multiset.Fintype

/-! The dimension of the full span of tensor powers. -/
noncomputable section
namespace QuantumSpectral
open Matrix Set ZeroInterDuality

variable {m n : ℕ}

private def positions (x y : Fin n → Fin m) : Sym (Fin m × Fin m) n :=
  ⟨Finset.univ.val.map (fun t => (x t, y t)), by simp⟩

private theorem positions_perm (x y : Fin n → Fin m) (π : Equiv.Perm (Fin n)) :
    positions (x ∘ π) (y ∘ π) = positions x y := by
  apply Subtype.ext
  change Finset.univ.val.map ((fun t => (x t, y t)) ∘ π) = _
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
  rfl

private theorem positions_full (s : Sym (Fin m × Fin m) n) :
    ∃ x y : Fin n → Fin m, positions x y = s := by
  let e := (Fintype.equivFinOfCardEq (α := ↥s.val) ((Multiset.card_coe _).trans s.property)).symm
  let f (t : ↥s.val) := (t : Fin m × Fin m)
  refine ⟨fun i => (f (e i)).1, fun i => (f (e i)).2, ?_⟩
  apply Subtype.ext
  change Finset.univ.val.map (f ∘ e) = s.val
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
  exact Multiset.map_univ_coe _

/-- Each multiset of row and column pairs occurs, and arbitrary functions
of those multisets give permutation invariant matrices. -/
theorem word_degree_eq (m n : ℕ) :
    Module.finrank ℂ (wordSpan (Set.univ : Set (Space m)) n) = Nat.multichoose (m^2) n := by
  refine le_antisymm (word_degree _ _) ?_
  let H := Sym (Fin m × Fin m) n
  let e := tupleEquivPow m n
  let L : (H → ℂ) →ₗ[ℂ] Space (m^n) :=
    { toFun := fun u => Matrix.of fun i j => u (positions (e i) (e j))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have eval (u : H → ℂ) (x y : Fin n → Fin m) :
      L u (e.symm x) (e.symm y) = u (positions x y) := by
    change u (positions (e (e.symm x)) (e (e.symm y))) = _
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  let W := wordSpan (Set.univ : Set (Space m)) n
  have mem (u : H → ℂ) : L u ∈ W := by
    apply sphere_span
    intro π x y
    rw [eval, eval, positions_perm]
  have hi : Function.Injective (L.codRestrict W mem) := by
    intro u v h
    have eq : L u = L v := congrArg Subtype.val h
    funext s
    obtain ⟨x,y,rfl⟩ := positions_full s
    rw [← eval u x y, ← eval v x y, eq]
  have h := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi (R := ℂ)] at h
  simpa only [H, Sym.card_sym_eq_multichoose, Fintype.card_prod, Fintype.card_fin, pow_two]
    using h

end QuantumSpectral
