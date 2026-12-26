import QuantumCommon.MaskGainShort
import QuantumCommon.SingularPairReflect
import QuantumCommon.EdgeMass
import QuantumCommon.CrossTarget

/-! A two-copy test for saturation, and reflection from any positive
block length to one copy. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory Real
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {I : Type} [Fintype I] [DecidableEq I] {A B : Sq I}

omit [DecidableEq I] in
theorem common_swap (A B : Sq I) : commonTraces A B = commonTraces B A := by
  ext
  constructor <;> rintro ⟨Z,hz,ha,hb,e⟩ <;> exact ⟨Z,hz,hb,ha,e⟩

theorem root_ends_iff (ha : A.PosSemidef) (hb : B.PosSemidef) :
    commonRoot A B ∈ commonTraces A B ↔
      commonProfile A B 0 ≤ sSup (commonTraces A B) ∨
      commonProfile B A 0 ≤ sSup (commonTraces B A) := by
  have h := common_trace_max ha hb
  constructor
  · exact fun e => mask_root_or_endpoint ha hb (h.2 e)
  · intro e
    have hu : commonRoot A B ≤ sSup (commonTraces A B) := by
      rcases e with l|r
      · exact ((profile_min ha hb).2 ⟨0,⟨le_rfl,zero_le_one⟩,rfl⟩).trans l
      · rw [← profile_one_swap ha hb,common_swap B A] at r
        exact ((profile_min ha hb).2 ⟨1,⟨zero_le_one,le_rfl⟩,rfl⟩).trans r
    rw [le_antisymm hu (trace_le_root ha hb h.1)]
    exact h.1

theorem root_square_test (ha : A.PosSemidef) (hb : B.PosSemidef) :
    commonRoot A B ∈ commonTraces A B ↔
    sSup (commonTraces (A ⊗ₖ A) (B ⊗ₖ B)) = sSup (commonTraces A B)^2 := by
  have h := common_trace_max ha hb
  have h' := common_trace_max (ha.kronecker ha) (hb.kronecker hb)
  constructor
  · intro e
    obtain ⟨s,hs,he⟩ := (profile_min ha hb).1
    have heq := (root_tensor_exact ha hb ha hb).2.mpr ⟨s,hs,he,he⟩
    have hu := trace_le_root (ha.kronecker ha) (hb.kronecker hb) h'.1
    rw [heq,← sq] at hu
    refine le_antisymm (hu.trans (pow_le_pow_left₀ (psd_root_nn ha hb) (h.2 e) 2)) ?_
    rw [sq]
    exact h'.2 (common_kron_mem h.1 h.1)
  · intro eq
    rw [root_ends_iff ha hb]
    by_contra! hn
    obtain ⟨w,hw,hg⟩ := mask_double_gain ha hb hn.1 hn.2
    exact hg.not_ge ((h'.2 hw).trans_eq eq)

theorem mass_saturation (ha : A.PosSemidef) (hb : B.PosSemidef)
    {n : ℕ} (hn : 0 < n) :
    commonRoot A B ^ n ≤ maximalMass A B n ↔ commonRoot A B ∈ commonTraces A B := by
  constructor
  · intro h
    rw [← root_tpow ha hb] at h
    have hi := mask_root_or_endpoint (tpow_psd ha n) (tpow_psd hb n) h
    exact (root_ends_iff ha hb).mpr (hi.imp (profile_zero_reflect ha hb hn)
      (profile_zero_reflect hb ha hn))
  · exact fun e => (mass_of_root_witness ha hb e n).ge

theorem critical_ray {n m : ℕ} {x y t : ℝ}
    (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hm : 0 < m)
    (he : (n:ℝ)*log (x/y) = m*t) (ht : x^n = commonRoot A (tiltRow B t)^m)
    {k : ℕ} (hk : 0 < k) :
    plainBlocks (crossPair x y) (binaryRows A B) (k*n) (k*m) ↔
    sSup (commonTraces (A ⊗ₖ A) (tiltRow B t ⊗ₖ tiltRow B t)) =
      sSup (commonTraces A (tiltRow B t))^2 := by
  have he' : ((k*n:ℕ):ℝ)*log (x/y) = ((k*m:ℕ):ℝ)*t := by
    rw [Nat.cast_mul,Nat.cast_mul,mul_assoc,he,mul_assoc]
  rw [cross_to_mass hx hy ha hb he',Nat.mul_comm k n,pow_mul,ht,← pow_mul,Nat.mul_comm m k,
    mass_saturation ha.1 (tiltRow_psd hb.1 t) (Nat.mul_pos hk hm),
    root_square_test ha.1 (tiltRow_psd hb.1 t)]

end QuantumCommon
