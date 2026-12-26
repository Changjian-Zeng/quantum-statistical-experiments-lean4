import LiftDefs

noncomputable section
namespace AnchorLift
open WordFixed

theorem choose_mesh (L B : ℝ) (p q k₀ : ℕ) {ε : ℝ} (ep : 0 < ε) :
    ∃ k M : ℕ, k₀ ≤ k ∧ 2 ≤ k ∧ 0 < M ∧ ∀ n : ℕ, M ≤ n →
      ∃ d : ℝ, 0 ≤ d ∧ (1/(k:ℝ))*L ≤ 1/5 ∧ (1/(k:ℝ))*(n*B-ε/4*n) ≤ d ∧
      n*(5*(1/(k:ℝ))*L^2) ≤ d ∧ ∀ e : ℕ, 0 < e → e ≤ (n+1)^p*(n+1)^q →
        ε/4*n + d + Real.log e ≤ ε*n := by
  obtain ⟨D,k₁,eq⟩ := mesh_error L B
  obtain ⟨k₂,le⟩ := exists_nat_gt (D / (ε/4))
  let k := max (max k₀ k₁) (max 2 k₂)
  have hk : k₀ ≤ k ∧ k₁ ≤ k ∧ 2 ≤ k ∧ k₂ ≤ k := by unfold k; omega
  have kp : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  have dh : D / (k:ℝ) ≤ ε/4 := by
    have l := (div_lt_iff₀ (by positivity : 0 < ε/4)).mp
      (le.trans_le (Nat.cast_le.mpr hk.2.2.2))
    rw [div_le_iff₀ kp,mul_comm]
    exact l.le
  obtain ⟨M,mp,bd⟩ := env_cutoff ε ep p q 1
  refine ⟨k,M,hk.1,hk.2.2.1,mp,?_⟩
  intro n hn
  obtain ⟨_,small,np,lo,hi⟩ := eq k hk.2.1 hk.2.2.1 n (ε/4*n) (by positivity)
  refine ⟨D/k*n,np,small,lo,hi,?_⟩
  intro e he he'
  linarith only [bd n hn e he he',mul_le_mul_of_nonneg_right dh (Nat.cast_nonneg n)]

end AnchorLift
#print axioms AnchorLift.choose_mesh
