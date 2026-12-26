import QuantumCommon.KeptFactor
import QuantumCommon.Subtrace

/-! Scale the second row of both experiments. Matching the two block
scales preserves the channel witnessing the original transformation. -/
noncomputable section
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped Kronecker ComplexOrder

variable {I J κ : Type}

def tiltRow (B : Sq I) (t : ℝ) := (Real.exp t : ℂ) • B

theorem tiltRow_psd [Fintype I] {B : Sq I} (hb : B.PosSemidef) (t : ℝ) :
    (tiltRow B t).PosSemidef :=
  hb.smul (show (0:ℂ) ≤ (Real.exp t : ℂ) by exact_mod_cast (Real.exp_pos t).le)

theorem tiltRow_tpow (B : Sq I) (t : ℝ) (n : ℕ) :
    tpow (tiltRow B t) n = tiltRow (tpow B n) (n*t) := by
  induction n with
  | zero => simp [tiltRow]; rfl
  | succ n ih =>
    change tiltRow B t ⊗ₖ tpow (tiltRow B t) n =
      tiltRow (B ⊗ₖ tpow B n) ((↑(n+1:ℕ):ℝ)*t)
    rw [ih]
    ext ⟨i,u⟩ ⟨j,v⟩
    simp only [tiltRow, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.exp_add, Complex.ofReal_mul]
    ring

theorem tiltRow_kron (B : Sq I) (L : Sq κ) (t : ℝ) :
    tiltRow B t ⊗ₖ L = tiltRow (B ⊗ₖ L) t := by
  ext ⟨i,u⟩ ⟨j,v⟩
  simp only [tiltRow, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,mul_assoc]

variable [Fintype I] [Fintype J] [Fintype κ]
  [DecidableEq I] [DecidableEq J] [DecidableEq κ]
  {A B : Sq I} {C D : Sq J} {K L : Sq κ} {n m : ℕ}

theorem scaled_block {t u : ℝ} (he : n*t = m*u)
    (h : fixedBlocks (binaryRows A B) (binaryRows C D) (binaryRows K L) n m) :
    fixedBlocks (binaryRows A (tiltRow B t)) (binaryRows C (tiltRow D u))
      (binaryRows K L) n m := by
  obtain ⟨Φ,hΦ⟩ := kept_word_iff.mpr h
  apply kept_word_iff.mp
  rw [tiltRow_tpow, tiltRow_tpow, tiltRow_kron, tiltRow_kron, he]
  refine ⟨Φ, fun i => ?_⟩
  fin_cases i
  · exact hΦ 0
  · have hy : Φ.toLinearMap (tpow B n ⊗ₖ L) = tpow D m ⊗ₖ L := hΦ 1
    change Φ.toLinearMap ((Real.exp (m*u) : ℂ) • (tpow B n ⊗ₖ L)) =
      (Real.exp (m*u) : ℂ) • (tpow D m ⊗ₖ L)
    rw [map_smul,hy]

theorem scaled_factor (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hk : IsQuantumState K) (hl : IsQuantumState L)
    {c : ℝ} (hp : 0 < c) (hw : c ∈ commonTraces K L)
    (h : fixedBlocks (binaryRows A B) (binaryRows C D) (binaryRows K L) n m) :
    maximalMass A B n * c ≤ maximalMass C D m := by
  have h₁ := tpow_psd ha n
  have h₂ := tpow_psd hb n
  exact (common_kron_lower h₁ h₂ hp hw).trans
    (kept_mass_upper h₁ h₂ hk.1 hl.1 hk.2 hl.2 (kept_word_iff.mpr h))

end QuantumCommon
