import QuantumCommon.CalibTrit

/-! Every target row has codimension one. -/
namespace QuantumCommon
open Module
variable {n : ℕ}

theorem trit_rank_eq (i : SharpLabels n) :
    finrank ℂ (tritTarget n i) = n + 1 := by
  let f : tritTarget n i →ₗ[ℂ] (Option (Fin n) → ℂ) :=
    { toFun := fun v j => v.val (Option.elim j (tritHead n i.1) fun k => some (some k))
      map_add' := by intro v w; funext k; cases k <;> rfl
      map_smul' := by intro c v; funext k; cases k <;> rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro v w he
      have hh : v.val (tritHead n i.1) = w.val (tritHead n i.1) := congrFun he none
      have ht : tritTail v.val = tritTail w.val := funext fun k => congrFun he (some k)
      have hm : v.val (tritHead n (!i.1)) = w.val (tritHead n (!i.1)) := by
        have hv : v.val (tritHead n (!i.1)) = tritForm (tritTail v.val) i.2 := v.property
        have hw : w.val (tritHead n (!i.1)) = tritForm (tritTail w.val) i.2 := w.property
        rw [hv,hw,ht]
      apply Subtype.ext
      funext k
      rcases k with _|(_|j)
      · cases h : i.1 <;> simp [tritHead,h] at hh hm <;> assumption
      · cases h : i.1 <;> simp [tritHead,h] at hh hm <;> assumption
      · exact congrFun ht j
    · intro x
      let z := fun j => x (some j)
      let a := fun b : Bool => if b = i.1 then x none else tritForm z i.2
      have hm : tritPoint a z ∈ tritTarget n i :=
        trit_point_mem a z i (by cases h : i.1 <;> simp [a,h])
      refine ⟨⟨_,hm⟩,?_⟩
      funext j
      cases j with
      | none =>
        change tritPoint a z (tritHead n i.1) = x none
        rw [trit_head_point]
        simp [a]
      | some j => rfl
  simpa using (LinearEquiv.ofBijective f hf).finrank_eq

theorem trit_rank (i : SharpLabels n) : finrank ℂ (tritTarget n i) ≤ n+1 :=
  (trit_rank_eq i).le

end QuantumCommon
