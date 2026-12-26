import AnchorTwinCharacter

noncomputable section
namespace AnchorRates

variable {A : Type*} [CommRing A] [Algebra ℝ A]

def twinCenter (p q ρ : A →ₐ[ℝ] ℝ) (t : A)
    (g : ∀ a, (a - ρ a • (1 : A)) * t ∈ twin p q) : A →ₗ[ℝ] twin p q where
  toFun a := ⟨(a - ρ a • (1 : A)) * t, g a⟩
  map_add' a b := by
    apply Subtype.ext
    change (a + b - ρ (a + b) • (1 : A)) * t =
      (a - ρ a • (1 : A)) * t + (b - ρ b • (1 : A)) * t
    rw [← add_mul, map_add, add_smul]
    congr 1
    abel
  map_smul' r a := by
    apply Subtype.ext
    change (r • a - ρ (r • a) • (1 : A)) * t = r • ((a - ρ a • (1 : A)) * t)
    rw [← smul_mul_assoc, smul_sub, map_smul, smul_eq_mul, mul_smul]

theorem twinCenter_mul (p q ρ : A →ₐ[ℝ] ℝ) (t : A)
    (g : ∀ a, (a - ρ a • (1 : A)) * t ∈ twin p q) (a b : A) :
    twinCenter p q ρ t g (a * b) = twinAct p q a (twinCenter p q ρ t g b) +
      ρ b • twinCenter p q ρ t g a := by
  apply Subtype.ext
  change (a * b - ρ (a * b) • (1 : A)) * t =
    a * ((b - ρ b • (1 : A)) * t) + ρ b • ((a - ρ a • (1 : A)) * t)
  rw [← mul_assoc, ← smul_mul_assoc, ← add_mul, map_mul, mul_sub, mul_smul_comm, mul_one,
    smul_sub, smul_smul, mul_comm (ρ b)]
  congr 1
  abel

theorem twin_tangent (p q ρ : A →ₐ[ℝ] ℝ) (ℓ : twin p q →ₗ[ℝ] ℝ)
    (h : ∀ a v, ℓ (twinAct p q a v) = ρ a * ℓ v)
    (z : ∀ v : twin p q, ρ v.val = 0) :
    (ρ = p ∨ ρ = q) ∧ ∃ D : A →ₗ[ℝ] ℝ, (∀ v : twin p q, D v.val = ℓ v) ∧
      ∀ a b, D (a * b) = ρ a * D b + D a * ρ b := by
  have hz := twin_factor p q ρ z
  obtain ⟨t, ht, g⟩ := twin_gate p q ρ hz
  refine ⟨hz, ℓ.comp (twinCenter p q ρ t g), ?_, ?_⟩
  · intro v
    have eq : twinCenter p q ρ t g v.val = twinAct p q t v := by
      apply Subtype.ext
      change (v.val - ρ v.val • (1 : A)) * t = t * v.val
      rw [z, zero_smul, sub_zero, mul_comm]
    rw [LinearMap.comp_apply, eq, h, ht, one_mul]
  · intro a b
    simp only [LinearMap.comp_apply, twinCenter_mul, map_add, h, map_smul, smul_eq_mul]
    rw [mul_comm (ρ b)]

end AnchorRates

#print axioms AnchorRates.twinCenter
#print axioms AnchorRates.twinCenter_mul
#print axioms AnchorRates.twin_tangent
