import RootRecovery

namespace CongruentForms
open JointGrid SingleSign

variable {L : Type} {g : Packet L → ℝ} {Z : Packet L} {A : ℕ → Packet L}
    {u : ℕ → ℂ} {y : Z.D → ℝ}

theorem root_moment_bounds [Nonempty Z.D] (a : RootValues g Z A u y) (k : ℕ) :
    peak y ^ (k+1) ≤ ((g Z : ℂ)^(k+1)*u (k+1)).re ∧
    ((g Z : ℂ)^(k+1)*u (k+1)).re ≤ (Fintype.card Z.D : ℝ) * peak y ^ (k+1) := by
  have h := peak_bounds (fun i => pow_pos (a.pos i) (k+1))
  rw [peak_pow a.pos] at h
  rw [← a.moment k, diagonal_trace]
  simpa only [← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.ofReal_re] using h

end CongruentForms
#print axioms CongruentForms.root_moment_bounds
