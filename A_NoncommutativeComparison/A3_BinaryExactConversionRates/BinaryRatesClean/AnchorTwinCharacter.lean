import AnchorTwin

noncomputable section
namespace AnchorRates

variable {A : Type*} [CommRing A] [Algebra ℝ A]

theorem twin_factor (p q ρ : A →ₐ[ℝ] ℝ) (h : ∀ v : twin p q, ρ v.val = 0) :
    ρ = p ∨ ρ = q := by
  by_cases hp : ρ = p
  · exact Or.inl hp
  obtain ⟨a, ha⟩ : ∃ a, ρ a ≠ p a := by
    by_contra! hh
    exact hp (AlgHom.ext hh)
  right
  apply AlgHom.ext
  intro b
  let v : twin p q :=
    ⟨(a - p a • (1 : A)) * (b - q b • (1 : A)), by
      constructor
      · change p ((a - p a • (1 : A)) * (b - q b • (1 : A))) = 0
        rw [map_mul, map_sub, map_smul, map_one, smul_eq_mul, mul_one, sub_self, zero_mul]
      · change q ((a - p a • (1 : A)) * (b - q b • (1 : A))) = 0
        rw [map_mul, map_sub q b, map_smul, map_one, smul_eq_mul, mul_one, sub_self, mul_zero]⟩
  have hv : ρ ((a - p a • (1 : A)) * (b - q b • (1 : A))) = 0 := h v
  simp only [map_mul, map_sub, map_smul, map_one, smul_eq_mul, mul_one] at hv
  exact sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left (sub_ne_zero.mpr ha))

theorem trace_gate (p q : A →ₐ[ℝ] ℝ) :
    ∃ t : A, p t = 1 ∧ ∀ a, (q a - p a) * q t = 0 := by
  by_cases hp : p = q
  · subst q
    exact ⟨1, map_one p, fun a => by rw [sub_self, zero_mul]⟩
  obtain ⟨a, ha⟩ : ∃ a, p a ≠ q a := by
    by_contra! hh
    exact hp (AlgHom.ext hh)
  refine ⟨(p a - q a)⁻¹ • (a - q a • (1 : A)), ?_, ?_⟩
  · rw [map_smul, map_sub, map_smul, map_one, smul_eq_mul, smul_eq_mul, mul_one,
      inv_mul_cancel₀ (sub_ne_zero.mpr ha)]
  · intro b
    simp only [map_smul, map_sub, map_one, smul_eq_mul, mul_one, sub_self, mul_zero]

theorem twin_gate (p q ρ : A →ₐ[ℝ] ℝ) (h : ρ = p ∨ ρ = q) :
    ∃ t : A, ρ t = 1 ∧ ∀ a, (a - ρ a • (1 : A)) * t ∈ twin p q := by
  rcases h with h | h
  · subst ρ
    obtain ⟨t, ht, hg⟩ := trace_gate p q
    refine ⟨t, ht, fun a => ?_⟩
    change p ((a - p a • (1 : A)) * t) = 0 ∧ q ((a - p a • (1 : A)) * t) = 0
    constructor
    · rw [map_mul, map_sub, map_smul, map_one, smul_eq_mul, mul_one, sub_self, zero_mul]
    · rw [map_mul, map_sub, map_smul, map_one, smul_eq_mul, mul_one, hg]
  · subst ρ
    obtain ⟨t, ht, hg⟩ := trace_gate q p
    refine ⟨t, ht, fun a => ?_⟩
    change p ((a - q a • (1 : A)) * t) = 0 ∧ q ((a - q a • (1 : A)) * t) = 0
    constructor
    · rw [map_mul, map_sub, map_smul, map_one, smul_eq_mul, mul_one, hg]
    · rw [map_mul, map_sub, map_smul, map_one, smul_eq_mul, mul_one, sub_self, zero_mul]

variable (p q : A →ₐ[ℝ] ℝ) (e : twin p q) (ℓ : twin p q →ₗ[ℝ] ℝ)
    (he : ℓ e = 1)
    (h : ∀ (a : A) (v : twin p q), ℓ (twinAct p q a v) = ℓ (twinAct p q a e) * ℓ v)

def twinCharacter : A →ₐ[ℝ] ℝ where
  toFun a := ℓ (twinAct p q a e)
  map_zero' := map_zero (ℓ.comp (twinActionMap p q e))
  map_one' := by
    have eq : twinAct p q 1 e = e := Subtype.ext (one_mul e.val)
    rw [eq, he]
  map_add' a b := map_add (ℓ.comp (twinActionMap p q e)) a b
  map_mul' a b := by rw [twinAct_mul, h]
  commutes' r := by
    have eq : twinAct p q (algebraMap ℝ A r) e = r • e :=
      Subtype.ext (Algebra.smul_def r e.val).symm
    change ℓ (twinAct p q (algebraMap ℝ A r) e) = r
    rw [eq, map_smul, he, smul_eq_mul, mul_one]

theorem twinCharacter_mem (v : twin p q) :
    twinCharacter p q e ℓ he h v.val = twinCharacter p q e ℓ he h e.val * ℓ v := by
  change ℓ (twinAct p q v.val e) = ℓ (twinAct p q e.val e) * ℓ v
  rw [show twinAct p q v.val e = twinAct p q e.val v from Subtype.ext (mul_comm _ _), h]

end AnchorRates

#print axioms AnchorRates.twin_factor
#print axioms AnchorRates.trace_gate
#print axioms AnchorRates.twin_gate
#print axioms AnchorRates.twinCharacter
#print axioms AnchorRates.twinCharacter_mem
