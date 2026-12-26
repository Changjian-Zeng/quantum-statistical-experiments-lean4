import NewtonData

noncomputable section
namespace SingleSign
open Polynomial

variable {D F : Type} [Fintype D] [Fintype F]

theorem product_roots {z : D → ℂ} (hz : ∀ i, z i ≠ 0) :
    (∏ i, (1 + C (z i) * X)).roots = Finset.univ.val.map (fun i => -(z i)⁻¹) := by
  have ne : ∏ i, (1 + C (z i) * X) ≠ 0 := by
    intro h
    have e := newton_constant z
    rw [h,coeff_zero] at e
    exact zero_ne_one e
  rw [Polynomial.roots_prod _ _ ne,← Multiset.bind_singleton]
  apply Multiset.bind_congr
  intro i _
  simpa only [map_one,mul_one,add_comm] using
    Polynomial.roots_C_mul_X_add_C (1:ℂ) (hz i)

theorem root_equiv {x : D → ℂ} {y : F → ℂ}
    (h : Finset.univ.val.map x = Finset.univ.val.map y) :
    ∃ e : D ≃ F, ∀ i, x i = y (e i) := by
  classical
  have a (t : ℂ) : Fintype.card {i // x i = t} = Fintype.card {i // y i = t} := by
    have e := congrArg (Multiset.countP (fun z => z = t)) h
    rw [Multiset.countP_map,Multiset.countP_map] at e
    rw [Fintype.card_subtype,Fintype.card_subtype,Finset.card_def,Finset.card_def,
      Finset.filter_val,Finset.filter_val]
    exact e
  let u := fun t => Fintype.equivOfCardEq (a t)
  exact ⟨Equiv.ofFiberEquiv u,fun i => (Equiv.ofFiberEquiv_map u i).symm⟩

theorem complex_unique {x : D → ℂ} {y : F → ℂ} (hx : ∀ i, x i ≠ 0) (hy : ∀ j, y j ≠ 0)
    (h : (∏ i, (1 + C (x i) * X)) = ∏ j, (1 + C (y j) * X)) :
    ∃ e : D ≃ F, ∀ i, x i = y (e i) := by
  have eq := congrArg Polynomial.roots h
  rw [product_roots hx,product_roots hy] at eq
  obtain ⟨e,he⟩ := root_equiv eq
  exact ⟨e,fun i => inv_injective (neg_injective (he i))⟩

theorem parameters_unique {x : D → ℝ} {y : F → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j)
    (h : (∏ i, (1 + C (x i : ℂ) * X)) = ∏ j, (1 + C (y j : ℂ) * X)) :
    ∃ e : D ≃ F, ∀ i, x i = y (e i) := by
  obtain ⟨e,he⟩ := complex_unique (x := fun i => (x i:ℂ)) (y := fun j => (y j:ℂ))
    (fun i => Complex.ofReal_ne_zero.mpr (hx i).ne')
    (fun j => Complex.ofReal_ne_zero.mpr (hy j).ne') h
  exact ⟨e,fun i => Complex.ofReal_injective (he i)⟩

end SingleSign

#print axioms SingleSign.product_roots
#print axioms SingleSign.root_equiv
#print axioms SingleSign.complex_unique
#print axioms SingleSign.parameters_unique
