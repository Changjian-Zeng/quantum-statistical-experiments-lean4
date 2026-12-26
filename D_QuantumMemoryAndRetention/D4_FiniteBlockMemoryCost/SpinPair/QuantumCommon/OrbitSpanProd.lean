import QuantumCommon.MemoryFactor

/-! A common branch and a dimension bound in the presence of a tensor factor. -/
namespace QuantumCommon
open Matrix
open scoped Kronecker

variable {ι τ κ : Type} [Fintype κ]

/-- The auxiliary vector is chosen once, before the commuting matrix M. -/
theorem orbit_prod_branch [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
    (L : κ → Matrix (ι × τ) (ι × τ) ℂ) (a b : ι) {T : Matrix τ τ ℂ}
    (ht : T ≠ 0) (hu : ∑ j, L j * (L j)ᴴ = 1)
    (he : ∀ j, L j * (single a b 1 ⊗ₖ T) = (single a b 1 ⊗ₖ T) * L j) :
    ∃ j, ∃ v : τ → ℂ, v ≠ 0 ∧ ∀ M : Matrix (ι × τ) (ι × τ) ℂ, L j * M = M * L j →
      M *ᵥ (fun x => (Pi.single a 1 : ι → ℂ) x.1 * v x.2) ∈ LinearMap.range (L j).mulVecLin := by
  let E := single a b (1 : ℂ) ⊗ₖ T
  have hn : E ^ 1 ≠ 0 := by
    rw [pow_one]
    intro hz
    apply ht
    ext i j
    simpa [E, kronecker_apply] using congrArg (fun A => A (a,i) (b,j)) hz
  obtain ⟨j,hj⟩ := unital_hit L hu hn
  rw [pow_one] at hj
  obtain ⟨y,hy⟩ : ∃ y, (E * L j) *ᵥ Pi.single y 1 ≠ 0 := by
    by_contra! hz
    apply hj
    exact Matrix.ext_of_mulVec_single fun i => by rw [hz,zero_mulVec]
  let v := fun t => (E * L j) (a,t) y
  have hcol : (E * L j) *ᵥ Pi.single y 1 = fun x => (Pi.single a 1 : ι → ℂ) x.1 * v x.2 := by
    rw [mulVec_single_one]
    funext x
    obtain ⟨i,t⟩ := x
    by_cases hi : i = a
    · subst i
      simp [v]
    · simp [Matrix.mul_apply,E,Ne.symm hi,hi]
  have hv : v ≠ 0 := by
    intro h
    apply hy
    rw [hcol]
    funext z
    simp [h]
  refine ⟨j,v,hv,fun M hm => ⟨M *ᵥ (E *ᵥ Pi.single y 1), ?_⟩⟩
  have hjm : L j * E = E * L j := he j
  rw [mulVecLin_apply, mulVec_mulVec _ (L j) M, hm, ← mulVec_mulVec,
    mulVec_mulVec _ (L j), hjm, hcol]

/-- The second factor can be different at every index. -/
theorem orbit_prod_independent {f : κ → ι → ℂ} {g : κ → τ → ℂ}
    (hf : LinearIndependent ℂ f) (hg : ∀ t, g t ≠ 0) :
    LinearIndependent ℂ (fun t => fun z : ι × τ => f t z.1 * g t z.2) := by
  rw [Fintype.linearIndependent_iff] at hf ⊢
  intro c hc t
  obtain ⟨a,ha⟩ := Function.ne_iff.mp (hg t)
  have h : ∑ j, (c j * g j a) • f j = 0 := by
    funext i
    have he := congrFun hc (i,a)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at he ⊢
    simpa only [mul_assoc, mul_comm (g _ a)] using he
  exact (mul_eq_zero.mp (hf _ h t)).resolve_right ha

/-- One range contains the entire independent family of product vectors. -/
theorem orbit_prod_rank [Fintype ι] [Fintype τ] {f : κ → ι → ℂ} {g : κ → τ → ℂ}
    {L : Matrix (ι × τ) (ι × τ) ℂ} (hf : LinearIndependent ℂ f)
    (hg : ∀ t, g t ≠ 0) (hm : ∀ t, (fun z : ι × τ => f t z.1 * g t z.2) ∈
      LinearMap.range L.mulVecLin) : Fintype.card κ ≤ L.rank := by
  let u : κ → LinearMap.range L.mulVecLin := fun t => ⟨_, hm t⟩
  have hu : LinearIndependent ℂ u :=
    LinearIndependent.of_comp (LinearMap.range L.mulVecLin).subtype
      (orbit_prod_independent hf hg)
  exact hu.fintype_card_le_finrank

end QuantumCommon
