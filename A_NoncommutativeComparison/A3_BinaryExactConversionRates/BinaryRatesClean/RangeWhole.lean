import RangeStep

noncomputable section
namespace SphereMoments

variable {E H : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup H] [Module ℝ H]
    {q : H → ℝ} {U : Submodule ℝ H} {F T : E →ₗ[ℝ] H} {C : ℝ}

theorem inc_all (h : F.range ≤ U) (k : T.range ≤ U) (t : ℝ) :
    (F + t • T).range ≤ U := by
  rintro _ ⟨x, rfl⟩
  exact U.add_mem (h ⟨x, rfl⟩) (U.smul_mem t (k ⟨x, rfl⟩))

theorem range_whole (nn : ∀ f, 0 ≤ q f) (sub : ∀ f g, q (f-g) ≤ 2*q f + 2*q g)
    (sc : ∀ r : ℝ, ∀ f, q (r • f) = r^2 * q f)
    (inc : ∀ r : ℝ, (F + r • T).range ≤ U) (c : 0 ≤ C)
    (est : ∀ t : ℝ, t ∈ Set.Icc 0 1 → ∀ z, q (T z) ≤ C * q ((F + t • T) z))
    (a : Approximates q U F.range) : Approximates q U (F + T).range := by
  obtain ⟨N, hN⟩ := exists_nat_gt (32 * C + 1)
  have p : 0 < (N : ℝ) := by linarith
  have d : (1 / (N : ℝ)) ^ 2 * C ≤ 1 / 32 := by
    field_simp
    nlinarith [sq_nonneg ((N : ℝ) - 1)]
  have step (i : ℕ) (hi : i ≤ N) :
      Approximates q U (F + ((i : ℝ) / N) • T).range := by
    induction i with
    | zero => simpa using a
    | succ i ih =>
      have l : i ≤ N := by omega
      have m : (i : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one p).mpr (by exact_mod_cast l)⟩
      apply range_step nn sub sc inc c _ (est _ m) (ih l)
      rwa [Nat.cast_succ, ← sub_div, add_sub_cancel_left]
  simpa only [div_self p.ne', one_smul] using step N le_rfl

end SphereMoments

#print axioms SphereMoments.inc_all
#print axioms SphereMoments.range_whole
