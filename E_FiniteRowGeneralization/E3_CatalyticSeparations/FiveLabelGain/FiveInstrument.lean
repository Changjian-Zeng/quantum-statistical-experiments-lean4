import FiveMass

namespace FiveLabelGain
open Matrix BlockDiagMemory
open scoped Kronecker

abbrev Slot := G × G × Fin 4
abbrev vacant (j : Slot) : Prop := j.1 = j.2.1 ∧ j.2.2 = 3
abbrev Branch := {j : Slot // ¬ vacant j}

theorem branch_count : Fintype.card Branch = 95 := by
  let E : {j : Slot // vacant j} ≃ G :=
    { toFun := fun j => j.val.1
      invFun := fun s => ⟨(s,s,3), rfl, rfl⟩
      left_inv := by
        rintro ⟨⟨s,t,j⟩, hst, hj⟩
        change s = t at hst
        change j = 3 at hj
        subst t j
        rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_subtype_compl vacant, Fintype.card_congr E]
  norm_num [Slot, G]

variable (A : Amplitudes)

def op (i : Branch) : Matrix Codomain Domain ℂ := L A i.val.1 i.val.2.1 i.val.2.2

theorem op_sum {M : Type} [AddCommMonoid M] (F : Matrix Codomain Domain ℂ → M)
    (hF : F 0 = 0) :
    ∑ i, F (op A i) = ∑ s, ∑ t, ∑ j, F (L A s t j) := by
  let q (k : Slot) := F (L A k.1 k.2.1 k.2.2)
  have hv : ∑ i : {j : Slot // vacant j}, q i.val = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [q, i.property.2, L_three, skip, i.property.1, hF]
  have he := Fintype.sum_subtype_add_sum_subtype vacant q
  rw [hv, zero_add] at he
  change ∑ i : Branch, q i.val = _
  rw [he, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, q]

theorem op_effect : ∑ i, (op A i)ᴴ * op A i = 1 := by
  rw [op_sum A (fun M => Mᴴ * M) (by simp)]
  exact effect A

theorem op_action (i : Row) :
    ∑ j, op A j * (X i ⊗ₖ Z i) * (op A j)ᴴ = Y i ⊗ₖ Z i := by
  rw [op_sum A (fun M => M * (X i ⊗ₖ Z i) * Mᴴ) (by simp)]
  exact total_action A i

theorem channel_exists :
    ∃ Φ : CPTPMap Domain Codomain, Φ.krausLen = 95 ∧
      ∀ i, Φ.apply (X i ⊗ₖ Z i) = Y i ⊗ₖ Z i := by
  obtain ⟨B⟩ := amplitudes_exist
  let E := (Fintype.equivFin Branch).symm
  let Φ : CPTPMap Domain Codomain :=
    { krausLen := Fintype.card Branch
      kraus := fun j => op B (E j)
      trace_preserving := by
        rw [E.sum_comp (fun i => (op B i)ᴴ * op B i)]
        exact op_effect B }
  refine ⟨Φ, branch_count, fun i => ?_⟩
  change ∑ j, op B (E j) * (X i ⊗ₖ Z i) * (op B (E j))ᴴ = _
  rw [E.sum_comp (fun k => op B k * (X i ⊗ₖ Z i) * (op B k)ᴴ)]
  exact op_action B i

end FiveLabelGain
