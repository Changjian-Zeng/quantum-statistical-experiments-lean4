import QuantumCommon.PolarSpan
import QuantumCommon.ArcWord

namespace QuantumCommon
open Filter Topology Matrix
open scoped Kronecker

variable {d a : ℕ} {Q : Matrix (Fin a) (Fin a) ℂ}
    {K : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ}

/-- On the common parameter plane the first curve may vanish even at the
origin. Accumulating zeros force the entire first curve to vanish. -/
private theorem polar_split_scaled {b : ℂ} (A : ℂ → Matrix (Fin d) (Fin d) ℂ)
    (B : ℂ → Matrix (Fin a) (Fin a) ℂ)
    (ha : arcEntire A) (hb : arcEntire B) (hb0 : B 0 = b • Q) (hb' : b ≠ 0)
    (hq : Q.IsHermitian) (hn : Q ≠ 0) (hs : ∀ z, Q * B z = B z)
    (h : ∀ z, A z ≠ 0 → B z ≠ 0 → ∃ c : ℂ, (B z)ᴴ * B z = c • Q) :
    ∀ᶠ z in 𝓝 (0:ℂ), A z = 0 ∨ ∃ b : ℂ, b ≠ 0 ∧ B z = b • Q := by
  by_cases hz : ∀ᶠ z in 𝓝[≠] (0:ℂ), A z ≠ 0
  · have hg : ∀ᶠ z in 𝓝 (0:ℂ), ∃ c : ℂ, (B z)ᴴ * B z = c • Q := by
      rw [eventually_nhdsWithin_iff] at hz
      filter_upwards [hz] with z haz
      by_cases he : z = 0
      · subst z
        refine ⟨star b * b, ?_⟩
        have he : (B 0)ᴴ = star b • Q := by rw [hb0, conjTranspose_smul, hq.eq]
        rw [he, Matrix.smul_mul, hs, hb0, smul_smul]
      by_cases he' : B z = 0
      · exact ⟨0, by rw [he', Matrix.mul_zero, zero_smul]⟩
      exact h z (haz he) he'
    obtain ⟨i, j, hij⟩ : ∃ i j, B 0 i j ≠ 0 := by
      by_contra! he
      exact smul_ne_zero hb' hn (hb0.symm.trans (Matrix.ext he))
    filter_upwards [((hb i j).continuous.continuousAt).eventually_ne hij] with z hz'
    right
    let F := fun t => B (z * t)
    have hf (i j) : Differentiable ℂ (fun t => F t i j) :=
      (hb i j).comp ((differentiable_const z).mul differentiable_id)
    have ht : Tendsto (fun t => z * t) (𝓝 (0:ℂ)) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := z)).mul (tendsto_id (x := 𝓝 (0:ℂ)))
    obtain ⟨b, he⟩ := polar_scaled (b := b) F hf (by simp only [F, mul_zero, hb0]) hb' hq
      (fun t => hs _) (ht.eventually hg)
    simp only [F, mul_one] at he
    refine ⟨b, ?_, he⟩
    intro he'
    apply hz'
    rw [he, he', zero_smul, Matrix.zero_apply]
  · have ht : ∃ᶠ z in 𝓝[≠] (0:ℂ), A z = 0 := hz
    apply Eventually.of_forall
    intro z
    left
    ext i j
    have ha' : AnalyticOnNhd ℂ (fun z => A z i j) Set.univ :=
      fun z _ => (ha i j).analyticAt z
    have he : (fun z => A z i j) = (fun _ => (0:ℂ)) :=
      ha'.eq_of_frequently_eq (fun _ _ => analyticAt_const)
        (ht.mono fun w hw => by rw [hw, Matrix.zero_apply])
    exact congrFun he z

/-- A zero of the second curve at the endpoint is harmless. The scalar
factor is removed near the origin before analytically continuing. -/
theorem polar_scaled_commute {b : ℂ} (A : ℂ → Matrix (Fin d) (Fin d) ℂ)
    (B : ℂ → Matrix (Fin a) (Fin a) ℂ)
    (ha : arcEntire A) (hb : arcEntire B) (hb0 : B 0 = b • Q) (hb' : b ≠ 0)
    (hq : Q.IsHermitian) (hn : Q ≠ 0) (hs : ∀ z, Q * B z = B z)
    (h : ∀ z, A z ≠ 0 → B z ≠ 0 → ∃ c : ℂ, (B z)ᴴ * B z = c • Q)
    (hc : ∀ z, K * (A z ⊗ₖ B z) = (A z ⊗ₖ B z) * K) :
    K * (A 1 ⊗ₖ Q) = (A 1 ⊗ₖ Q) * K := by
  have hg : ∀ᶠ z in 𝓝 (0:ℂ), K * (A z ⊗ₖ Q) = (A z ⊗ₖ Q) * K := by
    filter_upwards [polar_split_scaled A B ha hb hb0 hb' hq hn hs h] with z hz
    rcases hz with hz | ⟨b, hne, hbz⟩
    · rw [hz]
      simp
    · have he : A z ⊗ₖ B z = b • (A z ⊗ₖ Q) := by
        ext i j
        simp only [hbz, Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply]
        ring
      have hh := hc z
      rw [he, Matrix.mul_smul, Matrix.smul_mul] at hh
      exact smul_right_injective _ hne hh
  ext i j
  have hd (r s) : Differentiable ℂ (fun z => (A z ⊗ₖ Q) r s) :=
    (ha r.1 s.1).mul_const (Q r.2 s.2)
  have hl : Differentiable ℂ (fun z => (K * (A z ⊗ₖ Q)) i j) := by
    simp only [Matrix.mul_apply]
    exact Differentiable.fun_sum fun l _ => (hd l j).const_mul _
  have hr : Differentiable ℂ (fun z => ((A z ⊗ₖ Q) * K) i j) := by
    simp only [Matrix.mul_apply]
    exact Differentiable.fun_sum fun l _ => (hd i l).mul_const _
  have he := AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hl.analyticAt z)
    (fun z _ => hr.analyticAt z) (hg.mono fun z hz => congrArg (fun M => M i j) hz)
  exact congrFun he 1

theorem polar_split (A : ℂ → Matrix (Fin d) (Fin d) ℂ)
    (B : ℂ → Matrix (Fin a) (Fin a) ℂ)
    (ha : arcEntire A) (hb : arcEntire B) (hb0 : B 0 = Q)
    (hq : Q.IsHermitian) (hn : Q ≠ 0) (hs : ∀ z, Q * B z = B z)
    (h : ∀ z, A z ≠ 0 → B z ≠ 0 → ∃ c : ℂ, (B z)ᴴ * B z = c • Q) :
    ∀ᶠ z in 𝓝 (0:ℂ), A z = 0 ∨ ∃ b : ℂ, b ≠ 0 ∧ B z = b • Q :=
  polar_split_scaled (b := 1) A B ha hb (by rw [one_smul, hb0]) one_ne_zero hq hn hs h

theorem polar_split_commute (A : ℂ → Matrix (Fin d) (Fin d) ℂ)
    (B : ℂ → Matrix (Fin a) (Fin a) ℂ)
    (ha : arcEntire A) (hb : arcEntire B) (hb0 : B 0 = Q)
    (hq : Q.IsHermitian) (hn : Q ≠ 0) (hs : ∀ z, Q * B z = B z)
    (h : ∀ z, A z ≠ 0 → B z ≠ 0 → ∃ c : ℂ, (B z)ᴴ * B z = c • Q)
    (hc : ∀ z, K * (A z ⊗ₖ B z) = (A z ⊗ₖ B z) * K) :
    K * (A 1 ⊗ₖ Q) = (A 1 ⊗ₖ Q) * K :=
  polar_scaled_commute (b := 1) A B ha hb (by rw [one_smul, hb0]) one_ne_zero hq hn hs h hc

end QuantumCommon
