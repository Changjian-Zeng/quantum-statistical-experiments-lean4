import Mathlib

noncomputable section
namespace AngleExtension
open Set Filter Topology
set_option maxHeartbeats 1300000

variable {E : Type} [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
  {B : Set E} {L : E →L[ℝ] ℝ} {T : E →L[ℝ] E}

structure Base (B : Set E) (L : E →L[ℝ] ℝ) : Prop where
  ne : B.Nonempty
  compact : IsCompact B
  convex : Convex ℝ B
  unit : ∀ x ∈ B, L x = 1

def generated (B : Set E) : Set E := {z | ∃ x ∈ B, ∃ r : ℝ, 0 ≤ r ∧ z = r • x}

def Preserves (B : Set E) (T : E →L[ℝ] E) : Prop :=
  ∀ x ∈ B, T x ∈ generated B

namespace Base
variable (b : Base B L)
include b

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] in
theorem factor {z : E} (h : z ∈ generated B) :
    0 ≤ L z ∧ ∃ x ∈ B, z = L z • x := by
  obtain ⟨x,p,r,q,rfl⟩ := h
  rw [map_smul,b.unit x p,smul_eq_mul,mul_one]
  exact ⟨q,x,p,rfl⟩

theorem closed : IsClosed (generated B) := by
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp b.compact
  let A : Set (E × B) := {p | 0 ≤ L p.1 ∧ p.1 = L p.1 • p.2.val}
  have w : IsClosed A :=
    (isClosed_le continuous_const (L.continuous.comp continuous_fst)).inter
      (isClosed_eq continuous_fst ((L.continuous.comp continuous_fst).smul
        (continuous_subtype_val.comp continuous_snd)))
  have e : generated B = Prod.fst '' A := by
    ext x
    constructor
    · intro hx
      obtain ⟨u,y,p,t⟩ := b.factor hx
      exact ⟨(x,⟨y,p⟩),⟨u,t⟩,rfl⟩
    rintro ⟨⟨x,y⟩,⟨u,t⟩,rfl⟩
    exact ⟨y,y.property,L x,u,t⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ w

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] in
theorem zero : (0 : E) ∈ generated B := by
  obtain ⟨x,h⟩ := b.ne
  exact ⟨x,h,0,le_rfl,(zero_smul _ _).symm⟩

theorem scale {z : E} (h : z ∈ generated B) {a : ℝ} (p : 0 ≤ a) :
    a • z ∈ generated B := by
  obtain ⟨q,x,r,e⟩ := b.factor h
  exact ⟨x,r,a * L z,mul_nonneg p q,by rw [mul_smul,← e]⟩

theorem add {x y : E} (p : x ∈ generated B) (q : y ∈ generated B) :
    x+y ∈ generated B := by
  obtain ⟨u,a,i,r,hi⟩ := p
  obtain ⟨v,c,j,s,hj⟩ := q
  rcases (add_nonneg r s).eq_or_lt with z | z
  · have l : i = 0 := by linarith
    have k : j = 0 := by linarith
    simpa only [hi,hj,l,k,zero_smul,add_zero] using b.zero
  have e : i/(i+j) + j/(i+j) = 1 := by rw [← add_div,div_self z.ne']
  refine ⟨_,b.convex a c (div_nonneg r z.le) (div_nonneg s z.le) e,i+j,z.le,?_⟩
  rw [hi,hj,smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ z.ne',mul_div_cancel₀ _ z.ne']

theorem positive {x : E} (p : x ∈ generated B) (q : Preserves B T) :
    T x ∈ generated B := by
  obtain ⟨z,h,r,u,rfl⟩ := p
  rw [map_smul]
  exact b.scale (q z h) u

theorem inequality {x : E} {r : ℝ} (hx : x ∈ B) (h : T x - r • x ∈ generated B) :
    r ≤ L (T x) := by
  have q := (b.factor h).1
  rwa [map_sub,map_smul,b.unit x hx,smul_eq_mul,mul_one,sub_nonneg] at q

end Base
end AngleExtension
