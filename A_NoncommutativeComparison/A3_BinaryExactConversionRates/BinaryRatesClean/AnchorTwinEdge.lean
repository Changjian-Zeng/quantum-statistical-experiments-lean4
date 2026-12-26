import AnchorTwinCases

namespace AnchorRates

variable {A : Type*} [CommRing A] [Algebra ℝ A]

theorem twin_half {ν : A →ₐ[ℝ] ℝ} {D : A →ₗ[ℝ] ℝ} {u : A} (hu : ν u = 1)
    (hd : ∀ a b, D (a * b) = ν a * D b + D a * ν b) (he : D (1 - u^2) = 1) :
    D u = -(1 / 2) ∧ D 1 - D u = 1 / 2 := by
  have h := hd 1 1
  rw [one_mul, map_one ν] at h
  rw [map_sub, pow_two, hd, hu] at he
  constructor <;> linarith

variable {p q : A →ₐ[ℝ] ℝ} {S : Set A} {K : Set (twin p q)} {e w : twin p q}

structure TwinEdge (K : Set (twin p q)) (u : A) (w : twin p q) : Prop where
  witness : ∃ (x y z : A) (j : ℕ) (α : ℝ) (v : twin p q), w.val = x - y ∧
    y^j = u * z ∧ 0 < α ∧ v ∈ K ∧ v.val = x - (α • (1 : A) + (1 - α) • u)

theorem twin_edge_ne {u : A} (edge : TwinEdge K u w) {ρ : A →ₐ[ℝ] ℝ}
    (hk : ∀ v ∈ K, 0 ≤ ρ v.val) (hw : ρ w.val ≤ 0) : ρ u ≠ 0 := by
  intro hz
  obtain ⟨x, y, z, j, α, v, hwv, hyz, ha, hv, hvx⟩ := edge.witness
  have hy : ρ y = 0 := by
    apply eq_zero_of_pow_eq_zero (n := j)
    rw [← map_pow, hyz, map_mul, hz, zero_mul]
  have hx := hk v hv
  rw [hvx, map_sub, map_add, map_smul, map_smul, map_one, hz, smul_eq_mul, smul_eq_mul] at hx
  rw [hwv, map_sub, hy] at hw
  linarith

def TwinTests (p q : A →ₐ[ℝ] ℝ) (S : Set A) (K : Set (twin p q)) (u : A)
    (w : twin p q) : Prop :=
  (∃ ρ : A →ₐ[ℝ] ℝ, (∀ a ∈ S, 0 ≤ ρ a) ∧ 0 < ρ u ∧ ρ u < 1 ∧
    (∀ v ∈ K, 0 ≤ ρ v.val) ∧ ρ w.val ≤ 0) ∨
  (∃ ρ : A →ₐ[ℝ] ℝ, (∀ a ∈ S, 0 ≤ ρ a) ∧ 1 < ρ u ∧
    (∀ v ∈ K, ρ v.val ≤ 0) ∧ 0 ≤ ρ w.val) ∨
  (∃ (ν : A →ₐ[ℝ] ℝ) (D : A →ₗ[ℝ] ℝ), (ν = p ∨ ν = q) ∧ D u = -(1 / 2) ∧
    (∀ a b, D (a * b) = ν a * D b + D a * ν b) ∧
    (∀ v ∈ K, 0 ≤ D v.val) ∧ D w.val ≤ 0)

theorem twin_tests {u : A} (hu : u ∈ S) (up : p u = 1) (uq : q u = 1)
    (he : e.val = 1 - u^2) (edge : TwinEdge K u w) (sig : TwinSignals p q S K e w) :
    TwinTests p q S K u w := by
  rcases sig with ⟨ρ, pos, z, hk, hw⟩ | ⟨ρ, pos, z, hk, hw⟩ | ⟨ν, D, eq, z, rule, hk, hw⟩
  · have hp := lt_of_le_of_ne (pos u hu) (twin_edge_ne edge hk hw).symm
    refine Or.inl ⟨ρ, pos, hp, ?_, hk, hw⟩
    rw [he, map_sub, map_one, map_pow] at z
    nlinarith
  · have hp := pos u hu
    refine Or.inr (Or.inl ⟨ρ, pos, ?_, hk, hw⟩)
    rw [he, map_sub, map_one, map_pow] at z
    nlinarith
  · have hν : ν u = 1 := eq.elim (fun h => h.symm ▸ up) (fun h => h.symm ▸ uq)
    rw [he] at z
    exact Or.inr (Or.inr ⟨ν, D, eq, (twin_half hν rule z).1, rule, hk, hw⟩)

end AnchorRates

#print axioms AnchorRates.twin_half
#print axioms AnchorRates.TwinEdge
#print axioms AnchorRates.twin_edge_ne
#print axioms AnchorRates.TwinTests
#print axioms AnchorRates.twin_tests
