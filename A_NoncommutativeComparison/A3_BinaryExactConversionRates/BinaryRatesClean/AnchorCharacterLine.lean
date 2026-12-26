import AnchorCharacterShift

noncomputable section
namespace AnchorRates
open Set
set_option maxHeartbeats 1200000

variable {A : Type*} [CommRing A] [Algebra ℝ A] (ν : A →ₐ[ℝ] ℝ)

structure ScalarShift (K : Set ν.toLinearMap.ker) (e : ν.toLinearMap.ker) (u : ℝ → A) : Prop where
  zero : u 0 = 1
  add : ∀ a b, u (a+b) = u a * u b
  anchor : ∀ t, ν (u t) = 1
  unit : e.val = u 1 - 1
  nonneg : ∀ t, 0 ≤ t → ∃ v ∈ K, v.val = u t - 1

def Brackets (K : Set ν.toLinearMap.ker) (u : ℝ → A) (x : A) : Prop :=
  ∃ a b : ℝ, (∃ v ∈ K, v.val = x - u a) ∧ (∃ v ∈ K, v.val = u b - x)

def anchorSlopes (S : Set A) (K : Set ν.toLinearMap.ker) (e : ν.toLinearMap.ker)
    (u : ℝ → A) (x y : A) : Set ℝ :=
  {r | (∃ ρ : A →ₐ[ℝ] ℝ, (∀ a ∈ S, 0 ≤ ρ a) ∧
         ((0 < ρ e.val ∧ ∀ v ∈ K, 0 ≤ ρ v.val) ∨ (ρ e.val < 0 ∧ ∀ v ∈ K, ρ v.val ≤ 0)) ∧
         r = (Real.log (ρ x) - Real.log (ρ y)) / Real.log (ρ (u 1))) ∨
       (∃ D : A →ₗ[ℝ] ℝ, D e.val = 1 ∧
         (∀ a b, D (a*b) = ν a * D b + D a * ν b) ∧
         (∀ v ∈ K, 0 ≤ D v.val) ∧ r = D x - D y)}

variable {ν} {S : Set A} {K : Set ν.toLinearMap.ker} {e w : ν.toLinearMap.ker}
    {u : ℝ → A} {x y : A} {t : ℝ}

theorem bracket_pos (s : ScalarShift ν K e u) (hx : Brackets ν K u x)
    (ρ : A →ₐ[ℝ] ℝ) (h : (∀ v ∈ K, 0 ≤ ρ v.val) ∨ (∀ v ∈ K, ρ v.val ≤ 0)) : 0 < ρ x := by
  obtain ⟨a,b,⟨v,hv,f⟩,⟨z,hz,g⟩⟩ := hx
  rcases h with h|h
  · have p := h v hv
    rw [f,map_sub,sub_nonneg] at p
    exact (character_pos ρ u s.zero s.add a).trans_le p
  · have p := h z hz
    rw [g,map_sub,sub_nonpos] at p
    exact (character_pos ρ u s.zero s.add b).trans_le p

theorem shift_log (s : ScalarShift ν K e u) (ρ : A →ₐ[ℝ] ℝ)
    (h : (∀ v ∈ K, 0 ≤ ρ v.val) ∨ (∀ v ∈ K, ρ v.val ≤ 0)) (t : ℝ) :
    Real.log (ρ (u t)) = Real.log (ρ (u 1)) * t := by
  have h' : (∀ a, 0 ≤ a → 1 ≤ ρ (u a)) ∨ (∀ a, 0 ≤ a → ρ (u a) ≤ 1) := by
    rcases h with p|q
    · left
      intro a ha
      obtain ⟨v,hv,g⟩ := s.nonneg a ha
      have l := p v hv
      rwa [g,map_sub,map_one,sub_nonneg] at l
    · right
      intro a ha
      obtain ⟨v,hv,g⟩ := s.nonneg a ha
      have l := q v hv
      rwa [g,map_sub,map_one,sub_nonpos] at l
  rw [character_shift ρ u s.zero s.add h' t,Real.log_exp]

theorem shift_derivative (s : ScalarShift ν K e u) (D : A →ₗ[ℝ] ℝ)
    (p : D e.val = 1) (hd : ∀ a b, D (a*b) = ν a * D b + D a * ν b)
    (h : ∀ v ∈ K, 0 ≤ D v.val) (t : ℝ) : D (u t) = t := by
  have z : D 1 = 0 := by
    have f := hd 1 1
    rw [one_mul,map_one ν,one_mul,mul_one] at f
    linarith
  rw [s.unit,map_sub,z,sub_zero] at p
  refine tangent_shift ν D hd u s.add s.anchor p ?_ t
  intro a ha
  obtain ⟨v,hv,g⟩ := s.nonneg a ha
  have l := h v hv
  rwa [g,map_sub,z,sub_zero] at l

end AnchorRates
#print axioms AnchorRates.ScalarShift
#print axioms AnchorRates.Brackets
#print axioms AnchorRates.anchorSlopes
#print axioms AnchorRates.bracket_pos
#print axioms AnchorRates.shift_log
#print axioms AnchorRates.shift_derivative