import AnchorEigen

noncomputable section
namespace AnchorRates
open Set Filter
set_option maxHeartbeats 1400000

variable {A : Type*} [CommRing A] [Algebra ℝ A] {S K : Set A} {x y z w : A}
    {ρ : A →ₐ[ℝ] ℝ} {t r : ℝ}

structure FreeCone (S K : Set A) : Prop where
  zero : (0:A) ∈ S
  one : (1:A) ∈ S
  add : ∀ {x y}, x ∈ S → y ∈ S → x+y ∈ S
  smul : ∀ {a : ℝ} {x}, 0 ≤ a → x ∈ S → a • x ∈ S
  mul : ∀ {x y}, x ∈ S → y ∈ S → x*y ∈ S
  stable : ∀ a ∈ S, ∀ v ∈ K, a*v ∈ K
  span : ∀ a : A, ∃ p ∈ S, ∃ q ∈ S, a = p-q

def FreeBox (K : Set A) (x : A) : Prop :=
  ∃ a b : ℝ, x - Real.exp a • (1:A) ∈ K ∧ Real.exp b • (1:A) - x ∈ K

structure FreeData (S K : Set A) : Prop where
  base : OrderBase K (1:A)
  cone : FreeCone S K
  box : ∀ x ∈ S, x ≠ 0 → FreeBox K x

def FreeRead (S K : Set A) (ρ : A →ₐ[ℝ] ℝ) : Prop :=
  (∀ x ∈ S, 0 ≤ ρ x) ∧ (∀ v ∈ K, 0 ≤ ρ v)

def freeAct (a : A) : A →ₗ[ℝ] A where
  toFun v := a*v
  map_add' x y := mul_add a x y
  map_smul' c v := mul_smul_comm c a v

theorem free_state (b : OrderBase K (1:A)) (m : FreeCone S K) :
    ∃ ρ : A →ₐ[ℝ] ℝ, FreeRead S K ρ := by
  obtain ⟨ℓ,p,h,g⟩ := span_state b m.span freeAct (fun a d v => sub_mul a d v)
    m.stable (fun a d v => mul_left_comm a d v)
  let R : A →ₐ[ℝ] ℝ := {
    toFun := ℓ
    map_zero' := map_zero ℓ
    map_add' := map_add ℓ
    map_one' := p
    map_mul' := fun a d => by
      have t : ℓ (a*d) = ℓ (a*1) * ℓ d := g a d
      rwa [mul_one] at t
    commutes' := fun c => by
      change ℓ (algebraMap ℝ A c) = c
      rw [Algebra.algebraMap_eq_smul_one,map_smul,p,smul_eq_mul,mul_one] }
  refine ⟨R,fun a ha => ?_,h⟩
  exact h a (by simpa only [mul_one] using m.stable a ha 1 b.unit)

theorem free_separate (b : OrderBase K (1:A)) (m : FreeCone S K)
    (bad : ∀ z ∈ S, z ≠ 0 → z*w ∉ K) :
    ∃ ρ : A →ₐ[ℝ] ℝ, FreeRead S K ρ ∧ ρ w ≤ 0 := by
  let Q := {v | ∃ z ∈ S, v + z*w ∈ K}
  have sub : K ⊆ Q := by
    intro v hv
    exact ⟨0,m.zero,by rw [zero_mul,add_zero]; exact hv⟩
  have base : OrderBase Q (1:A) := by
    refine ⟨sub b.zero,?_,?_,sub b.unit,?_,?_⟩
    · rintro x y ⟨a,ha,hx⟩ ⟨d,hd,hy⟩
      refine ⟨a+d,m.add ha hd,?_⟩
      rw [add_mul,add_add_add_comm]
      exact b.add hx hy
    · rintro c x hc ⟨z,hz,h⟩
      exact ⟨c • z,m.smul hc hz,by rw [smul_mul_assoc,← smul_add]; exact b.smul hc h⟩
    · rintro ⟨z,hz,p⟩
      by_cases h : z = 0
      · rw [h,zero_mul,add_zero] at p
        exact b.proper p
      have t := b.add b.unit p
      rw [← add_assoc,add_neg_cancel,zero_add] at t
      exact bad z hz h t
    · intro v
      obtain ⟨c,hc⟩ := b.bound v
      exact ⟨c,sub hc⟩
  have cone : FreeCone S Q := by
    refine ⟨m.zero,m.one,m.add,m.smul,m.mul,?_,m.span⟩
    rintro a ha v ⟨z,hz,h⟩
    exact ⟨a*z,m.mul ha hz,by rw [mul_assoc,← mul_add]; exact m.stable a ha _ h⟩
  obtain ⟨ρ,h,p⟩ := free_state base cone
  have l := p (-w) ⟨1,m.one,by rw [one_mul,neg_add_cancel]; exact b.zero⟩
  rw [map_neg,neg_nonneg] at l
  exact ⟨ρ,⟨h,fun v hv => p v (sub hv)⟩,l⟩

theorem free_bounds (h : FreeRead S K ρ) (bz : FreeBox K z) :
    ∃ a b : ℝ, Real.exp a ≤ ρ z ∧ ρ z ≤ Real.exp b := by
  obtain ⟨a,b,p,q⟩ := bz
  have u := h.2 _ p
  have v := h.2 _ q
  rw [map_sub,map_smul,map_one,smul_eq_mul,mul_one,sub_nonneg] at u v
  exact ⟨a,b,u,v⟩

theorem free_pos (h : FreeRead S K ρ) (bz : FreeBox K z) : 0 < ρ z := by
  obtain ⟨a,_,p,_⟩ := free_bounds h bz
  exact (Real.exp_pos a).trans_le p

end AnchorRates
#print axioms AnchorRates.FreeCone
#print axioms AnchorRates.FreeBox
#print axioms AnchorRates.FreeData
#print axioms AnchorRates.FreeRead
#print axioms AnchorRates.freeAct
#print axioms AnchorRates.free_state
#print axioms AnchorRates.free_separate
#print axioms AnchorRates.free_bounds
#print axioms AnchorRates.free_pos