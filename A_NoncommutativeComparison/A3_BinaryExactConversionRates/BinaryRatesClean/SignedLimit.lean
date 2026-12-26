import SignedWeights

noncomputable section
namespace RayForms
open Real Filter Topology
set_option maxHeartbeats 850000

variable {J : Type} [Fintype J] [Nonempty J] {a b : J → ℝ} {d R : ℝ}

theorem signed_limit (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hd : 0 < d)
    (H : ∀ t : J → ℝ, (∀ i, 0 < t i) → (∑ i, t i * b i) = 1 →
      ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → R ≤ (∑ i, t i * ((t i ^ (-d) + ε) * a i)) + ε * C) :
    R ≤ signedSum a b d ^ d := by
  obtain ⟨p,eq,val⟩ := signed_weights ha hb hd
  let t := signedWeight a b d
  obtain ⟨C,le⟩ := H t p eq
  let F : ℝ → ℝ := fun ε => (∑ i, t i * ((t i ^ (-d) + ε) * a i)) + ε * C
  have hc : Continuous F := by unfold F; fun_prop
  have h0 : F 0 = signedSum a b d ^ d := by
    simp only [F,add_zero,zero_mul]
    rw [← val]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc,sub_eq_add_neg,rpow_add (p i),rpow_one]
  rw [← h0]
  apply ge_of_tendsto (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0))
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact le ε hε

theorem signed_root {u : ℝ} (hu : 0 ≤ u) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hd : 0 < d) (H : u ≤ signedSum a b d ^ d) : u ^ d⁻¹ ≤ signedSum a b d := by
  have h := rpow_le_rpow hu H (inv_pos.mpr hd).le
  rwa [← rpow_mul (signed_sum_pos ha hb d).le,mul_inv_cancel₀ hd.ne',rpow_one] at h

end RayForms
#print axioms RayForms.signed_limit
#print axioms RayForms.signed_root