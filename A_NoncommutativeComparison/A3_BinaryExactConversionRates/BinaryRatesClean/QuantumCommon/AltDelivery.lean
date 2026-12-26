import Mathlib.Analysis.Complex.ExponentialBounds
import QuantumCommon.AltApprox
import QuantumCommon.AltQuadSize

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K : ℕ} {c : ℝ}


/-- All lengths use the very scale selected by the subgrid with its
    specified multiplicative correction. -/
theorem altApprox_delivery (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hu : binFailure X < 1) :
    ∃ A B D M : ℕ, ∀ l k : ℕ, 0 < k → ∃ N : ℕ,
      2 ≤ N ∧ (winNetNat N).card ≤ M*(l+1)^2*k ∧
      ∀ n m : ℕ, n ≤ l → m ≤ l →
      ∀ (u : WinFace (fun i => tensorPowerMat (X i) n))
        (v : WinFace (fun i => tensorPowerMat (Y i) m)),
        ∃ S : Finset ℚ, S ⊆ winNetNat N ∧ S.card ≤ altDim u.W v.W ∧
        altCut u v S = altCut u v (winNetNat N) ∧
        let c := altCut u v S * Real.exp (1/(k:ℝ))
        let q := binFailure X
        let start := binFlagCount 2 q + 3 * (D*m+5+max (A*n) (B*m))^3 * binFlagCount (3/2) q
        let repair := binFlagCount c q + binFlagCount (Fintype.card (u.W × v.W)) q +
          4 * binFlagCount 2 q
        altCut u v S ≤ altOpt u v ∧ altOpt u v ≤ c ∧
        ∀ j : ℕ, plainBlocks X Y j (m*((j-start)/(n+repair))) := by
  obtain ⟨A,B,hAB⟩ := winMoment_meets hx hy hu
  obtain ⟨D,hD⟩ := altScale_power_le hx (hy 0).1
  obtain ⟨M,hM⟩ := altApprox_uniform hx hy
  refine ⟨A,B,D,M,fun l k hk => ?_⟩
  obtain ⟨N,hN,hcard,h⟩ := hM l k hk
  refine ⟨N,hN,hcard,fun n m hn hm u v => ?_⟩
  obtain ⟨S,hst,_,hs,he,h₁,h₂,Ψ,_,hΨ⟩ := h n m hn hm u v
  refine ⟨S,hst,hs,he,?_⟩
  have he' : Real.exp (1/(k:ℝ)) ≤ 2^2 := by
    have h₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
    have h₂ := Real.exp_le_exp.mpr (one_div_le_one_div_of_le zero_lt_one h₁)
    rw [div_one] at h₂
    linarith [Real.exp_one_lt_three]
  have ht : altCut u v S * Real.exp (1/(k:ℝ)) ≤ (2:ℝ)^(D*m+2) := by
    rw [pow_add]
    have h₀ := (altOpt_spec (fun i => tensorPowerMat_isQuantumState (hx i) n)
      (fun i => tensorPowerMat_isQuantumState (hy i) m) u v).2.1
    exact mul_le_mul (h₁.trans (h₀.trans (hD n m u v))) he' (by positivity) (by positivity)
  obtain ⟨_,_,_,_,_,ho⟩ := hAB n m u v Ψ _ _ hΨ ht
  exact ⟨h₁,h₂,ho⟩

end QuantumCommon
