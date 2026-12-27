import NcDimBound
import NcDecodeLocal

namespace NoncommutingTargetRates
open Finset Matrix
variable {m g : ℕ} {D I O : Type} [DecidableEq D]

variable [Fintype D]

theorem dim_zero_at (a : D) (w : Fin m → Letter D) (j : Fin m) (hj : j ∈ dimSupport w)
    (F : (Fin m → SlotPair D) → ℂ)
    (h : ∀ z : SlotPair D → Fin m → SlotPair D, (∀ x, z x j = x) →
      (∀ x y k, k ≠ j → z x k = z y k) →
      ∃ c : ℂ, ∀ x, F (z x) = c * (if x.1 = x.2 then 1 else 0)) :
    DimTransform a w F = 0 := by
  let e := (Equiv.piSplitAt j (fun _ => SlotPair D)).symm
  dsimp only
  rw [← e.sum_comp,Fintype.sum_prod_type,sum_comm]
  refine sum_eq_zero fun u _ => ?_
  let z := fun x => e (x,u)
  have hz (x : SlotPair D) : z x j = x := by simp [z,e,Equiv.piSplitAt_symm_apply]
  have hh (x y : SlotPair D) (k : Fin m) (hk : k ≠ j) : z x k = z y k := by
    simp [z,e,Equiv.piSplitAt_symm_apply,hk]
  obtain ⟨c,hc⟩ := h z hz hh
  obtain ⟨t,ht⟩ : ∃ t, w j = .inr t := by
    cases hw : w j with
    | inl v => cases v; exact (mem_dimSupport.mp hj hw).elim
    | inr t => exact ⟨t,rfl⟩
  let x₀ : SlotPair D := ((a,a),(a,a))
  let B := ∏ k ∈ univ.erase j, DimDual a (w k) (z x₀ k)
  have he (x : SlotPair D) :
      (∏ k, DimDual a (w k) (z x k)) = DimDual a (.inr t) x * B := by
    rw [← mul_prod_erase _ _ (mem_univ j),hz,ht]
    congr 1
    exact prod_congr rfl fun k hk => by rw [hh x x₀ k (mem_erase.mp hk).1]
  calc
    _ = (c*B) * ∑ x : SlotPair D, DimDual a (.inr t) x * (if x.1 = x.2 then 1 else 0) := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      change F (z x) * (∏ k, DimDual a (w k) (z x k)) = _
      rw [he,hc]
      ring
    _ = 0 := by rw [dual_diag,mul_zero]

omit [Fintype D] in
theorem dim_slots_off {S : Finset (Fin m)} {A : Matrix (Fin m → D) (Fin m → D) ℂ}
    (h : SlotsOn S A) (j : Fin m) (hj : j ∉ S)
    (x y : SlotPair D → Fin m → D)
    (hx : ∀ u v k, k ≠ j → x u k = x v k) (hy : ∀ u v k, k ≠ j → y u k = y v k)
    (a : D) : ∃ c : ℂ, ∀ u, A (x u) (y u) =
      c * (if x u j = y u j then 1 else 0) := by
  obtain ⟨B,hB⟩ := h
  let u₀ : SlotPair D := ((a,a),(a,a))
  let P := fun u k => if x u k = y u k then (1:ℂ) else 0
  refine ⟨B (x u₀ ∘ Subtype.val) (y u₀ ∘ Subtype.val) *
    (∏ k ∈ Sᶜ.erase j, P u₀ k),?_⟩
  intro u
  have ex : x u ∘ (Subtype.val : ↥S → Fin m) = x u₀ ∘ Subtype.val :=
    funext fun k => hx u u₀ k (by intro he; exact hj (he ▸ k.property))
  have ey : y u ∘ (Subtype.val : ↥S → Fin m) = y u₀ ∘ Subtype.val :=
    funext fun k => hy u u₀ k (by intro he; exact hj (he ▸ k.property))
  have ep : (∏ k ∈ Sᶜ.erase j, P u k) = ∏ k ∈ Sᶜ.erase j, P u₀ k := by
    refine prod_congr rfl fun k hk => ?_
    unfold P
    rw [hx u u₀ k (mem_erase.mp hk).1,hy u u₀ k (mem_erase.mp hk).1]
  rw [hB,ex,ey,← prod_erase_mul _ (P u) (mem_compl.mpr hj),ep,← mul_assoc]

end NoncommutingTargetRates
