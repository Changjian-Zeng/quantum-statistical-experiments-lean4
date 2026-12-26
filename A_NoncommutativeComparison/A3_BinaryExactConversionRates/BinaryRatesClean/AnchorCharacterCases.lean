import AnchorCharacter

noncomputable section
namespace AnchorRates
open Set
set_option maxHeartbeats 1200000

variable {A : Type*} [CommRing A] [Algebra ℝ A] (ν : A →ₐ[ℝ] ℝ)
    (e : ν.toLinearMap.ker) (ℓ : ν.toLinearMap.ker →ₗ[ℝ] ℝ)

theorem character_cases (he : ℓ e = 1)
    (h : ∀ (a : A) (v : ν.toLinearMap.ker), ℓ (act ν a v) = ℓ (act ν a e) * ℓ v)
    {S : Set A} {K : Set ν.toLinearMap.ker}
    (hp : ∀ a ∈ S, 0 ≤ ℓ (act ν a e)) (hk : ∀ v ∈ K, 0 ≤ ℓ v) :
    (∃ ρ : A →ₐ[ℝ] ℝ, (∀ a ∈ S, 0 ≤ ρ a) ∧ 0 < ρ e.val ∧
      (∀ v ∈ K, 0 ≤ ρ v.val) ∧ (∀ w : ν.toLinearMap.ker, ℓ w ≤ 0 → ρ w.val ≤ 0)) ∨
    (∃ ρ : A →ₐ[ℝ] ℝ, (∀ a ∈ S, 0 ≤ ρ a) ∧ ρ e.val < 0 ∧
      (∀ v ∈ K, ρ v.val ≤ 0) ∧ (∀ w : ν.toLinearMap.ker, ℓ w ≤ 0 → 0 ≤ ρ w.val)) ∨
    (∃ D : A →ₗ[ℝ] ℝ, D e.val = 1 ∧
      (∀ a b, D (a*b) = ν a * D b + D a * ν b) ∧
      (∀ v ∈ K, 0 ≤ D v.val) ∧ (∀ w : ν.toLinearMap.ker, ℓ w ≤ 0 → D w.val ≤ 0)) := by
  let ρ := character ν e ℓ he h
  have b (v : ν.toLinearMap.ker) : ρ v.val = ρ e.val * ℓ v :=
    character_mem ν e ℓ he h v
  rcases lt_trichotomy 0 (ρ e.val) with p|z|q
  · refine Or.inl ⟨ρ,hp,p,fun v hv => ?_,fun w hw => ?_⟩
    · rw [b v]
      exact mul_nonneg p.le (hk v hv)
    · rw [b w]
      exact mul_nonpos_of_nonneg_of_nonpos p.le hw
  · refine Or.inr (Or.inr ⟨tangent ν ℓ,?_,tangent_rule ν e ℓ he h z.symm,?_,?_⟩)
    · rw [tangent_mem,he]
    · exact fun v hv => (hk v hv).trans_eq (tangent_mem ν ℓ v).symm
    · exact fun w hw => (tangent_mem ν ℓ w).trans_le hw
  · refine Or.inr (Or.inl ⟨ρ,hp,q,fun v hv => ?_,fun w hw => ?_⟩)
    · rw [b v]
      exact mul_nonpos_of_nonpos_of_nonneg q.le (hk v hv)
    · rw [b w]
      exact mul_nonneg_of_nonpos_of_nonpos q.le hw

end AnchorRates
#print axioms AnchorRates.character_cases