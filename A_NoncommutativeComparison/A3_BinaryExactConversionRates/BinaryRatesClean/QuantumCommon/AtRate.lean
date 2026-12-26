import QuantumCommon.AtPacket
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 2000000

variable {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq O} {X T : ℝ → ℝ → ℝ}
theorem atRead_rate [Nonempty O]
    {a ρ K c L r : ℝ} {N d : ℕ}
    (hx : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hX : AtRead Z X) (hT : AtRead Y T)
    (hg : ∀ u v, u ∈ Set.Icc (0:ℝ) 1 → v ∈ Set.Icc (0:ℝ) 1 → 0 ≤ T u v ∧ T u v ≤ X u v)
    (ha : 0 < a) (h : Exact Z (ternary (exp (-a)) (exp (-a))))
    (hρ : 0 ≤ ρ) (hu : ρ < 1)
    (hd : (((2:ℝ)⁻¹)^d)^2 ≤ (1-ρ)/(3+ρ))
    (hk : 1 ≤ K) (hc : 1 ≤ c) (hl : 1 ≤ L) (hr : 0 ≤ r) (ht : r*(a*N+log c) < a*N)
    (hw : ∀ m : ℕ, ∃ l : ℕ, m ≤ l ∧ JdRaw Z Y N (4^l) (4^l*N) ρ K (L*c^(4^l))) :
    EventuallyFloor (plainBlocks Z Y) r := by
  have hn : 0 < N := by
    by_contra! hn
    have e : N = 0 := by omega
    rw [e,Nat.cast_zero,mul_zero,zero_add] at ht
    exact (mul_nonneg hr (log_nonneg hc)).not_gt ht
  have hz := (jdGram_rays hρ hu).1
  refine jdFourth_rate (d := d) (K := 9*(K+1)) hx hy hz ha h hl hc (by linarith) hr ht ?_
  intro m
  obtain ⟨l,hml,hraw⟩ := hw m
  refine ⟨l,hml,?_,fun n hlt => atRead_supply hx hy hX hT
    (show 0 < (1+ρ)/2 by linarith) (by linarith) (by omega) (by positivity) ?_⟩
  · rw [mul_comm (L*c^(4^l))]
    exact jdRaw_compressed hρ hu hk (by positivity) le_rfl hd hraw
  · intro u v hu' hv'
    obtain ⟨ht₁,ht₂⟩ := hg u v hu' hv'
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlt.le) ht₁).trans
      (mul_le_mul_of_nonneg_left ht₂ (by positivity))

end QuantumCommon
