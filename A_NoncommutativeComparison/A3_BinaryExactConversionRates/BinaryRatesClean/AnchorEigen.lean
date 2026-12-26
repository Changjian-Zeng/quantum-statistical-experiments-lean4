import AnchorPull
import AnchorFixed

noncomputable section
namespace AnchorRates
open Set
set_option maxHeartbeats 1400000

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*}
    {K : Set V} {e : V}

theorem common_state (b : OrderBase K e) (L : ι → V →ₗ[ℝ] V)
    (stable : ∀ i, ∀ v ∈ K, L i v ∈ K)
    (comm : ∀ i j v, L i (L j v) = L j (L i v)) :
    ∃ ℓ : V →ₗ[ℝ] ℝ, ℓ e = 1 ∧ (∀ v ∈ K, 0 ≤ ℓ v) ∧
      ∀ i v, ℓ (L i v) = ℓ (L i e) * ℓ v := by
  obtain ⟨nk,ck,vk⟩ := anchor_states b
  let T (i : ι) := transfer (L i)
  let u := readUnit e
  have ct (i : ι) : Continuous (T i) := continuous_pi fun v => continuous_apply (L i v)
  have cu : Continuous u := continuous_apply e
  have q (i j : ι) (g : V → ℝ) : T i (T j g) = T j (T i g) :=
    funext fun v => congrArg g (comm j i v)
  obtain ⟨g,hg,h⟩ := joint_fixed_of nk ck vk T u ct cu (fun _ hx => hx.2.2.2)
    q (fun i => state_average (L i) (stable i) b.unit)
    (fun _ sub nf cf vf i fk => anchor_fixed nf cf vf (T i) u (ct i) cu
      (fun _ hx => (sub hx).2.2.2) (fun _ hx => (sub hx).2.2.1 _ (stable i _ b.unit)) fk)
  exact ⟨stateForm g hg,hg.2.2.2,hg.2.2.1,fun i v => congrFun (h i) v⟩

theorem span_state {A : Type*} [AddCommGroup A] {S : Set A}
    (b : OrderBase K e) (span : ∀ a : A, ∃ p ∈ S, ∃ q ∈ S, a = p - q)
    (M : A → V →ₗ[ℝ] V) (sub : ∀ a d v, M (a - d) v = M a v - M d v)
    (stable : ∀ a ∈ S, ∀ v ∈ K, M a v ∈ K)
    (comm : ∀ a d v, M a (M d v) = M d (M a v)) :
    ∃ ℓ : V →ₗ[ℝ] ℝ, ℓ e = 1 ∧ (∀ v ∈ K, 0 ≤ ℓ v) ∧
      ∀ a v, ℓ (M a v) = ℓ (M a e) * ℓ v := by
  obtain ⟨ℓ,h,p,r⟩ := common_state b (fun a : S => M a.val)
    (fun a => stable _ a.property) (fun a d => comm a.val d.val)
  refine ⟨ℓ,h,p,fun a v => ?_⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := span a
  rw [sub,sub,map_sub,map_sub,sub_mul]
  exact congrArg₂ (· - ·) (r ⟨x,hx⟩ v) (r ⟨y,hy⟩ v)

end AnchorRates
#print axioms AnchorRates.common_state
#print axioms AnchorRates.span_state

