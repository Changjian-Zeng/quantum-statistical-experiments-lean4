import AngleAverage

noncomputable section
namespace AngleExtension
open Set Filter Topology
set_option maxHeartbeats 1550000

variable {E ι : Type} [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
  {B : Set E} {L : E →L[ℝ] ℝ} {T : E →L[ℝ] E}

def slice (B : Set E) (T : E →L[ℝ] E) (r : ℝ) := B ∩ {x | T x = r • x}

namespace Base
variable (b : Base B L)
include b

theorem restrict {r : ℝ} (ne : (slice B T r).Nonempty) : Base (slice B T r) L := by
  refine ⟨ne,b.compact.inter_right (isClosed_eq T.continuous
    (continuous_const.smul continuous_id)),?_,fun x h => b.unit x h.1⟩
  rintro x ⟨p,h⟩ y ⟨q,k⟩ a c ha hc e
  refine ⟨b.convex p q ha hc e,?_⟩
  change T x = _ at h
  change T y = _ at k
  change T _ = _
  rw [map_add,map_smul,map_smul,h,k,smul_add,smul_comm a,smul_comm c]

theorem invariant {S : E →L[ℝ] E} {r : ℝ} (q : Preserves B S)
    (comm : Function.Commute T S) (ne : (slice B T r).Nonempty) :
    Preserves (slice B T r) S := by
  rintro x ⟨hx,h⟩
  obtain ⟨p,y,hy,e⟩ := b.factor (q x hx)
  rcases p.eq_or_lt with z|p
  · rw [← z,zero_smul] at e
    rw [e]
    exact (b.restrict ne).zero
  have k : T (S x) = r • S x := (comm x).trans (by rw [show T x = r • x from h,map_smul])
  rw [e,map_smul,smul_comm r] at k
  exact ⟨y,⟨hy,smul_right_injective _ p.ne' k⟩,_,p.le,e⟩

theorem finite_joint (T : ι → E →L[ℝ] E) (comm : ∀ i j, Function.Commute (T i) (T j))
    (q : ∀ i, Preserves B (T i)) (s : Finset ι) :
    ∃ x ∈ B, ∀ i ∈ s, T i x = L (T i x) • x := by
  classical
  induction s using Finset.induction_on generalizing B with
  | empty =>
    obtain ⟨x,h⟩ := b.ne
    exact ⟨x,h,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨r,_,x,hx,e⟩ := b.eigen (q i)
    have ne : (slice B (T i) r).Nonempty := ⟨x,hx,e⟩
    obtain ⟨y,hy,k⟩ := ih (b.restrict ne) (fun j => b.invariant (q j) (comm i j) ne)
    refine ⟨y,hy.1,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with h|h
    · subst j
      rw [show T i y = r • y from hy.2,map_smul,b.unit y hy.1,smul_eq_mul,mul_one]
    exact k j h

/-- No metrizability is needed for the common eigenvector. -/
theorem joint (T : ι → E →L[ℝ] E) (comm : ∀ i j, Function.Commute (T i) (T j))
    (q : ∀ i, Preserves B (T i)) :
    ∃ x ∈ B, ∀ i, 0 ≤ L (T i x) ∧ T i x = L (T i x) • x := by
  let A (i : ι) : Set E := {x | T i x = L (T i x) • x}
  have h (i : ι) : IsClosed (A i) := isClosed_eq (T i).continuous
    ((L.continuous.comp (T i).continuous).smul continuous_id)
  have f (s : Finset ι) : (B ∩ ⋂ i ∈ s, A i).Nonempty := by
    obtain ⟨x,hx,e⟩ := b.finite_joint T comm q s
    exact ⟨x,hx,mem_iInter₂.mpr e⟩
  obtain ⟨x,hx,y⟩ := b.compact.inter_iInter_nonempty A h f
  exact ⟨x,hx,fun i => ⟨(b.factor (q i x hx)).1,mem_iInter.mp y i⟩⟩

end Base
end AngleExtension
