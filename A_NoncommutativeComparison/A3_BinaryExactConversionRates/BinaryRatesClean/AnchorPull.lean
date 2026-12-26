import AnchorState
import AnchorJoint

noncomputable section
namespace AnchorRates
open Set
set_option maxHeartbeats 1400000

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*}
    {K : Set V} {e : V}

def readUnit (e : V) : (V → ℝ) →ₗ[ℝ] ℝ where
  toFun g := g e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def transfer (L : V →ₗ[ℝ] V) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun g v := g (L v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem state_average (L : V →ₗ[ℝ] V) (h : ∀ v ∈ K, L v ∈ K) (he : e ∈ K)
    (g : V → ℝ) (hg : g ∈ anchorStates K e) :
    (1 + readUnit e (transfer L g))⁻¹ • (g + transfer L g) ∈ anchorStates K e := by
  obtain ⟨a,s,p,r⟩ := hg
  have u := p _ (h e he)
  have b : 0 < 1 + g (L e) := add_pos_of_pos_of_nonneg one_pos u
  have t (v : V) : ((1 + readUnit e (transfer L g))⁻¹ • (g + transfer L g)) v =
      (1 + g (L e))⁻¹ * (g v + g (L v)) := rfl
  refine ⟨fun v w => ?_,fun c v => ?_,fun v hv => ?_,?_⟩
  · rw [t,t,t,map_add,a,a]
    ring
  · rw [t,t,map_smul,s,s]
    ring
  · rw [t]
    exact mul_nonneg (inv_nonneg.mpr b.le) (add_nonneg (p v hv) (p _ (h v hv)))
  · rw [t,r,inv_mul_cancel₀ b.ne']

def stateForm (g : V → ℝ) (hg : g ∈ anchorStates K e) : V →ₗ[ℝ] ℝ where
  toFun := g
  map_add' := hg.1
  map_smul' := hg.2.1

end AnchorRates
#print axioms AnchorRates.readUnit
#print axioms AnchorRates.transfer
#print axioms AnchorRates.state_average
#print axioms AnchorRates.stateForm
