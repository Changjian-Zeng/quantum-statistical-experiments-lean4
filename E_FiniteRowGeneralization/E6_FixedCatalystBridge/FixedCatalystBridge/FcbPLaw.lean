import FcbPPair

namespace FixedCatalystBridge
open Matrix QuantumCommon QCert BlockDiagMemory CatalyticStructure
open scoped Kronecker ComplexOrder MatrixOrder

variable {T : Type} [Fintype T] [DecidableEq T]

def PairLaw (p : T → T × T → ℝ) (s : ℝ) : Prop :=
  0 < s ∧ (∀ i e, 0 ≤ p i e) ∧ (∀ i, ∑ e, p i e = 1) ∧
    (∀ i e, i ≠ e.1 → i ≠ e.2 → p i e = 0) ∧
    (∀ i e, e.1 ≠ e.2 → i = e.1 ∨ i = e.2 → p i e = s)

theorem pair_law_many {s : ℝ} (hs : 0 < s) (h : (2 * (Fintype.card T - 1 : ℝ)) * s = 1) :
    ∃ p : T → T × T → ℝ, PairLaw p s := by
  let p := fun (i : T) (e : T × T) =>
    if e.1 = e.2 then 0 else (if i = e.1 then s else 0) + (if i = e.2 then s else 0)
  refine ⟨p,hs,?_,?_,?_,?_⟩
  · intro i e
    unfold p
    split_ifs <;> positivity
  · intro i
    have e (a b : T) : p i (a,b) = (if i = a then s else 0) + (if i = b then s else 0) -
        (if a = b then if i = a then s+s else 0 else 0) := by
      by_cases ha : a = b
      · subst b; by_cases he : i = a <;> simp [p,he]
      simp [p,ha]
    rw [Fintype.sum_prod_type]
    simp only [e,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    simp
    linarith
  · intro i e ha hb
    simp [p,ha,hb]
  intro i e he hi
  rcases hi with rfl|rfl <;> simp [p,he,he.symm]

theorem pair_law [Nonempty T] : ∃ (s : ℝ) (p : T → T × T → ℝ), PairLaw p s := by
  by_cases h : 1 < Fintype.card T
  · have hp : 0 < 2 * (Fintype.card T - 1 : ℝ) :=
      mul_pos (by norm_num) (sub_pos.mpr (by exact_mod_cast h))
    exact ⟨_,pair_law_many (inv_pos.mpr hp) (mul_inv_cancel₀ hp.ne')⟩
  have ht : Fintype.card T = 1 := le_antisymm (not_lt.mp h) Fintype.card_pos
  have hh := Fintype.card_le_one_iff_subsingleton.mp ht.le
  refine ⟨1,fun _ _ => 1,one_pos,fun _ _ => zero_le_one,?_,?_,fun _ _ _ _ => rfl⟩
  · intro i; simp [Fintype.card_prod,ht]
  intro i e ha _
  exact False.elim (ha (Subsingleton.elim _ _))

end FixedCatalystBridge

