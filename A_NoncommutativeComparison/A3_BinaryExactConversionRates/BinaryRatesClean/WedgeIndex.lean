import AltTrace

noncomputable section
namespace ExteriorPowers

abbrev WedgeIndex (D : Type) (k : ℕ) := {s : Finset D // s.card = k}

variable {D : Type} {k : ℕ}

def wedgeRange (x : Fin k ↪ D) : WedgeIndex D k :=
  ⟨Finset.univ.map x, by simp⟩

theorem wedge_count [DecidableEq D] [Fintype D] (s : WedgeIndex D k) :
    Fintype.card {x : Fin k ↪ D // wedgeRange x = s} = k.factorial := by
  have size : Fintype.card (Fin k) = Fintype.card s.val := by
    rw [Fintype.card_fin, Fintype.card_coe, s.property]
  let f : (Fin k ≃ s.val) → {x : Fin k ↪ D // wedgeRange x = s} := fun e =>
    ⟨⟨fun i => (e i).val, Subtype.val_injective.comp e.injective⟩, by
      apply Subtype.ext
      ext y
      rw [wedgeRange, Finset.mem_map]
      constructor
      · rintro ⟨i, _, rfl⟩
        exact (e i).property
      · intro hy
        obtain ⟨i, hi⟩ := e.surjective ⟨y, hy⟩
        exact ⟨i, Finset.mem_univ _, congrArg Subtype.val hi⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · intro a b h
      apply Equiv.ext
      intro i
      exact Subtype.ext (congrArg (fun z : {x : Fin k ↪ D // wedgeRange x = s} => z.val i) h)
    · intro x
      have mem (i : Fin k) : x.val i ∈ s.val := by
        rw [← congrArg Subtype.val x.property]
        exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
      let g : Fin k → s.val := fun i => ⟨x.val i, mem i⟩
      have inj : Function.Injective g :=
        fun _ _ h => x.val.injective (congrArg Subtype.val h)
      let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨inj, size⟩)
      exact ⟨e, Subtype.ext (Function.Embedding.ext (fun _ => rfl))⟩
  rw [← Fintype.card_congr (Equiv.ofBijective f bij),
    Fintype.card_equiv (Fintype.equivOfCardEq size), Fintype.card_fin]

theorem wedge_sum [Fintype D] [DecidableEq D] (p : D → ℂ) (k : ℕ) :
    (∑ x : Fin k ↪ D, ∏ i, p (x i)) =
      (k.factorial : ℂ) * ∑ s : WedgeIndex D k, ∏ i ∈ s.val, p i := by
  rw [← Fintype.sum_fiberwise wedgeRange, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  have prod (x : {x : Fin k ↪ D // wedgeRange x = s}) :
      (∏ i, p (x.val i)) = ∏ i ∈ s.val, p i := by
    rw [← congrArg Subtype.val x.property]
    exact (Finset.prod_map Finset.univ x.val p).symm
  simp only [prod, Finset.sum_const, Finset.card_univ, wedge_count, nsmul_eq_mul]

end ExteriorPowers
#print axioms ExteriorPowers.WedgeIndex
#print axioms ExteriorPowers.wedgeRange
#print axioms ExteriorPowers.wedge_count
#print axioms ExteriorPowers.wedge_sum
