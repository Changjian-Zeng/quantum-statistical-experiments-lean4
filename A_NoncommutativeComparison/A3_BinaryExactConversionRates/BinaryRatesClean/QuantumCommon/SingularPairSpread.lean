import QuantumCommon.CrossTarget

/-! A single auxiliary pair gives one positive prefactor simultaneously
at all repetitions of a matched finite block. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I] {A B : Sq I}
  {x y t : ℝ} {n m : ℕ}

theorem shared_ray_all (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B)
    (he : (n:ℝ)*log (x/y) = m*t)
    (h : sharedBlocks (crossPair x y) (binaryRows A B) n m) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c * (x^n)^k ≤ maximalMass A (tiltRow B t) (m*k) := by
  obtain ⟨κ,f,d,K,L,hk,hl,hs,hf⟩ := h
  obtain ⟨c,hp,hc⟩ := (positive_common_iff hk.1 hl.1).mpr hs
  have hu := crossLeft_state (x := x) ⟨hx.1.le,hx.2⟩
  have hv := crossRight_state (x := y) ⟨hy.1.le,hy.2⟩
  have h₁ : ∀ i, (crossPair x y i).trace = 1 := by
    intro i
    fin_cases i
    · exact hu.2
    · exact hv.2
  have h₂ : ∀ i, (binaryRows A B i).trace = 1 := by
    intro i
    fin_cases i
    · exact ha.2
    · exact hb.2
  have stab := fixed_stable (crossPair x y) (binaryRows A B) (binaryRows K L) h₁ h₂
  refine ⟨c,hp,fun k => ?_⟩
  have he' : (↑(n*k:ℕ):ℝ)*log (x/y) = (↑(m*k:ℕ):ℝ)*t := by
    rw [Nat.cast_mul,Nat.cast_mul,mul_right_comm,he,mul_right_comm]
  have hx' : x^(n*k) ≤ maximalMass (crossLeft x) (tiltRow (crossRight y) (log (x/y))) (n*k) :=
    (cross_to_mass hx hy hu hv (n := n*k) (m := n*k) (t := log (x/y)) rfl).mp
      (exact_id (fun i => tensorPowerMat (crossPair x y i) (n*k)))
  rw [mul_comm,← pow_mul]
  exact (mul_le_mul_of_nonneg_right hx' hp.le).trans
    (scaled_factor hu.1 (tiltRow_psd hv.1 _) hk hl hp hc (scaled_block he' (repeat_block stab hf k)))

theorem shared_ray_lower (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (_hn : 0 < n) (_hm : 0 < m)
    (he : (n:ℝ)*log (x/y) = m*t)
    (h : sharedBlocks (crossPair x y) (binaryRows A B) n m) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c * (x^n)^k ≤ maximalMass A (tiltRow B t) (m*k) :=
  shared_ray_all hx hy ha hb he h

end QuantumCommon
