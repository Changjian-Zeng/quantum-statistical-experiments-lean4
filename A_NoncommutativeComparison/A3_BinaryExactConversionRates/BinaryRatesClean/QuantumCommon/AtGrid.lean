import QuantumCommon.JdThreshold
noncomputable section
namespace QuantumCommon
open Real Finset
set_option maxHeartbeats 1400000


def AtMesh (L : ℕ) (u : ℝ) : Prop := ∃ j : ℕ, j ≤ L ∧ u = j / (L:ℝ)

def AtRound (L : ℝ) (e : ℝ) (G : ℝ → Prop) : Prop :=
  G 0 ∧ ∀ y ∈ Set.Icc (0:ℝ) 1, ∃ u, G u ∧ -e ≤ 2*L*(u-y) ∧ 2*L*(u-y) ≤ e

theorem atMesh_round {L : ℕ} (hL : 0 < L) : AtRound L 1 (AtMesh L) := by
  have hl : (0:ℝ) < L := by positivity
  refine ⟨⟨0,Nat.zero_le _,by simp⟩,?_⟩
  intro y hy
  let j := ⌊(L:ℝ)*y+1/2⌋₊
  have hu : (j:ℝ) ≤ L*y+1/2 := Nat.floor_le (by nlinarith [hy.1])
  have hd : (L:ℝ)*y+1/2 < j+1 := Nat.lt_floor_add_one _
  have hj : j < L+1 := by
    have h : (j:ℝ) < ↑(L+1 : ℕ) := by push_cast; nlinarith [hy.2]
    exact_mod_cast h
  refine ⟨j/(L:ℝ),⟨j,by omega,rfl⟩,?_⟩
  rw [mul_assoc,mul_sub,mul_div_cancel₀ _ hl.ne']
  constructor <;> linarith

def atClip (x : ℝ) := max 0 (min 1 x)

theorem atClip_mem (x : ℝ) : atClip x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem atClip_sq (x : ℝ) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    (z-atClip x)^2 ≤ (z-x)^2 := by
  unfold atClip
  rcases le_total x 0 with h|h
  · rw [max_eq_left ((min_le_right _ _).trans h)]
    nlinarith [hz.1]
  rcases le_total x 1 with hl|hl
  · rw [min_eq_right hl,max_eq_right h]
  · rw [min_eq_left hl,max_eq_right zero_le_one]
    nlinarith [hz.2]

def atEnergy (L D y z : ℝ) := D * (2*L)^2 * (z-y)^2

theorem atClip_step {D L z : ℝ} (hd : 0 < D) (hl : 0 < L)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (y w : ℝ) (hw : -D ≤ w) (hu : w ≤ D) :
    4*L*(z-y)*w + atEnergy L D (atClip (y + w/(2*L*D))) z ≤ atEnergy L D y z + D := by
  let s := w/(2*L*D)
  have hs : s*(2*L*D)=w := div_mul_cancel₀ _ (by positivity)
  have ht := mul_le_mul_of_nonneg_left (atClip_sq (y+s) hz)
    (show 0 ≤ D * (2*L)^2 by positivity)
  have hx : 4*L*(z-y)*w + D*(2*L)^2*(z-(y+s))^2 ≤ atEnergy L D y z + D := by
    apply le_of_mul_le_mul_left _ hd
    have he : w^2 ≤ D^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ D+w by linarith)]
    unfold atEnergy
    rw [← hs] at he ⊢
    linarith only [he]
  exact (add_le_add le_rfl ht).trans hx

end QuantumCommon
