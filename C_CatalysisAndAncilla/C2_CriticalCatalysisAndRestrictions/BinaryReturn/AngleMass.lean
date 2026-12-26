import AngleSection

noncomputable section
namespace AngleExtension
open Set Filter Topology
set_option maxHeartbeats 1450000

variable {E : Type} [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
  {B : Set E} {L : E →L[ℝ] ℝ} {T : E →L[ℝ] E}

def viable (B : Set E) (T : E →L[ℝ] E) (r : ℝ) : Set E :=
  B ∩ {x | T x - r • x ∈ generated B}

namespace Base

variable (b : Base B L)
include b

theorem max_level (q : Preserves B T) :
    ∃ r : ℝ, 0 ≤ r ∧ (viable B T r).Nonempty ∧
      ∀ t : ℝ, 0 ≤ t → (viable B T t).Nonempty → t ≤ r := by
  obtain ⟨x,hx,h⟩ := b.compact.exists_isMaxOn b.ne (L.continuous.comp T.continuous).continuousOn
  let M := L (T x)
  let A := (Icc (0:ℝ) M ×ˢ B) ∩
    {p : ℝ × E | T p.2 - p.1 • p.2 ∈ generated B}
  have compact : IsCompact A := (isCompact_Icc.prod b.compact).inter_right
    (b.closed.preimage ((T.continuous.comp continuous_snd).sub (continuous_fst.smul continuous_snd)))
  have m : 0 ≤ M := (b.factor (q x hx)).1
  have ne : A.Nonempty := ⟨(0,x),⟨⟨le_rfl,m⟩,hx⟩,by simpa using q x hx⟩
  obtain ⟨⟨r,z⟩,hz,k⟩ := compact.exists_isMaxOn ne continuous_fst.continuousOn
  refine ⟨r,hz.1.1.1,⟨z,hz.1.2,hz.2⟩,?_⟩
  rintro t p ⟨v,u,e⟩
  have c : L (T v) ≤ M := h u
  exact k (a := (t,v)) ⟨⟨⟨p,(b.inequality u e).trans c⟩,u⟩,e⟩

theorem gap {r : ℝ} (ne : (viable B T r).Nonempty)
    (missing : ∀ x ∈ B, T x ≠ r • x) :
    ∃ t : ℝ, r < t ∧ ∀ x ∈ viable B T r, t ≤ L (T x) := by
  have compact : IsCompact (viable B T r) := b.compact.inter_right
    (b.closed.preimage (T.continuous.sub (continuous_const.smul continuous_id)))
  obtain ⟨x,hx,h⟩ := compact.exists_isMinOn ne (L.continuous.comp T.continuous).continuousOn
  refine ⟨L (T x),lt_of_le_of_ne (b.inequality hx.1 hx.2) ?_,fun _ p => h p⟩
  intro z
  obtain ⟨_,v,_,e⟩ := b.factor hx.2
  rw [map_sub,map_smul,b.unit x hx.1,smul_eq_mul,mul_one,z,sub_self,zero_smul] at e
  exact missing x hx.1 (by rw [z]; exact sub_eq_zero.mp e)

theorem step (q : Preserves B T) {r t : ℝ} (p : 0 < t)
    (gap : ∀ x ∈ viable B T r, t ≤ L (T x))
    (x : viable B T r) :
    ∃ y : viable B T r, T x.val - t • y.val ∈ generated B := by
  have d := gap _ x.property
  have u := p.trans_le d
  obtain ⟨_,y,hy,e⟩ := b.factor (q x x.property.1)
  have a := b.positive x.property.2 q
  have l : T (T x.val - r • x.val) = L (T x.val) • (T y - r • y) := by
    rw [map_sub,map_smul,e,map_smul,smul_sub,smul_comm r,map_smul,b.unit _ hy,smul_eq_mul,mul_one]
  rw [l] at a
  have v := b.scale a (inv_pos.mpr u).le
  rw [inv_smul_smul₀ u.ne'] at v
  refine ⟨⟨y,hy,v⟩,y,hy,L (T x.val)-t,sub_nonneg.mpr d,?_⟩
  rw [sub_smul,← e]

theorem orbit (q : Preserves B T) {r t : ℝ} (ne : (viable B T r).Nonempty)
    (p : 0 < t) (gap : ∀ x ∈ viable B T r, t ≤ L (T x)) :
    ∃ x : ℕ → E, (∀ i, x i ∈ B) ∧ ∀ i, T (x i) - t • x (i+1) ∈ generated B := by
  choose f hf using b.step q p gap
  obtain ⟨x,hx⟩ := ne
  let z : ℕ → viable B T r := Nat.rec ⟨x,hx⟩ (fun _ y => f y)
  exact ⟨fun i => (z i).val,fun i => (z i).property.1,fun i => hf (z i)⟩

end Base
end AngleExtension
