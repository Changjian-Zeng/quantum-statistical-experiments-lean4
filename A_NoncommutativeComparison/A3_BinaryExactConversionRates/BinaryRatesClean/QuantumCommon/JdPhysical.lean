import QuantumCommon.JdRaw
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1600000
variable {I G U V : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {R : Fin 2 → Sq U}
    {W : Fin 2 → Sq V} {m n k i h u P M : ℕ}

/-- The physical source fixes the detector before any target is specified.
The attenuation depth is fixed by the one-copy angle. Only the raw
joint columns and the cofinal spectra at the actual lengths are requested. -/
theorem jdPhysical (hx : ∀ i, IsQuantumState (Z i))
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin) :
    ∃ a : ℝ, 0 < a ∧ ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 → ∃ d : ℕ,
      (((2:ℝ)⁻¹)^d)^2 ≤ (1-ρ)/(3+ρ) ∧
      ∀ {O : Type} [Fintype O] [DecidableEq O] {B : Fin 2 → Sq O}
        {N : ℕ} {K c L r : ℝ},
      (∀ i, IsQuantumState (B i)) → 1 ≤ K → 1 ≤ c → 1 ≤ L →
      0 ≤ r → r*(a*N+log c) < a*N →
      (∀ m : ℕ, ∃ l : ℕ, m ≤ l ∧
        JdRaw Z B N (4^l) (4^l*N) ρ K (L*c^(4^l)) ∧
        let v := 4^l*N
        let Λ := L*c^(4^l)*(9*(K+1))^(2*d*2^l)
        let n := v + (⌈log (1+Λ)/a⌉₊ + 1)
        let R := fun i => vecProj (jdGramRays ((1+ρ)/2) i)
        ∀ t : ℕ, 0 < t → ∃ P M : ℕ, 0 < M ∧ t*M ≤ P ∧
          JdRepairSpectrum (fun i => fcBlock R M i ⊗ₖ fcBlock Z (P*n) i)
            (fcBlock B (P*v))) →
      (∃ x y : ℕ, 0 < x ∧ plainBlocks Z B x y ∧ r < (y:ℝ)/x) ∧
        EventuallyFloor (plainBlocks Z B) r := by
  obtain ⟨a,ha,h⟩ := jdRoute_detect hx h₀ h₁
  refine ⟨a,ha,fun ρ hρ hu => ?_⟩
  obtain ⟨d,hd⟩ := jdFilter_angle hρ hu
  refine ⟨d,hd,?_⟩
  intro O _ _ B N K c L r hy hk hc hl hr ht hw
  refine h (E := 2*d*log (9*(K+1))) (F := log (2*L)) hy (log_nonneg (by linarith)) hr ht ?_
  intro m
  obtain ⟨l,hm,hraw,hs⟩ := hw m
  have heq : (2^l : ℕ)^2 = 4^l := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  refine ⟨2^l,hm.trans (Nat.lt_two_pow_self).le,
    L*c^((2^l : ℕ)^2)*(9*(K+1))^(2*d*2^l),by positivity,
    jdOverhead _ _ hl hc (by linarith),?_⟩
  rw [heq]
  refine ⟨Fin 2,inferInstance,inferInstance,inferInstance,jdGramRays ((1+ρ)/2),(jdGram_rays hρ hu).1,?_,hs⟩
  rw [mul_comm (L*c^(4^l))]
  exact jdRaw_compressed hρ hu hk (by positivity) le_rfl hd hraw

end QuantumCommon
