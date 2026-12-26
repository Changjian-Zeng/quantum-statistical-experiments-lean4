import QuantumCommon.KeptFactor
import QuantumCommon.TargetMass
import QuantumCommon.RootBracket
import QuantumCommon.CommonSupport

/-! A new catalyst may be chosen for every input-output length pair. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def sharedBlocks {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (X : Fin 2 → Sq I) (Y : Fin 2 → Sq J) (n m : ℕ) : Prop :=
  ∃ (κ : Type) (_f : Fintype κ) (_d : DecidableEq κ) (K L : Sq κ),
    IsQuantumState K ∧ IsQuantumState L ∧
    (∃ v, v ≠ 0 ∧ v ∈ LinearMap.range K.mulVecLin ∧ v ∈ LinearMap.range L.mulVecLin) ∧
    fixedBlocks X Y (binaryRows K L) n m

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {A B : Sq I} {C D : Sq J} {n m : ℕ}

theorem ordinary_shared {X : Fin 2 → Sq I} {Y : Fin 2 → Sq J}
    (h : plainBlocks X Y n m) : sharedBlocks X Y n m := by
  have hk := rightR_valid
  refine ⟨Bit, inferInstance, inferInstance, rightR, rightR,
    ⟨hk.1.posSemidef,hk.2⟩,⟨hk.1.posSemidef,hk.2⟩,
    (positive_common_iff hk.1.posSemidef hk.1.posSemidef).mp
      (positive_common_trace hk.1 hk.1), ?_⟩
  exact exact_kron h (exact_id (binaryRows rightR rightR))

theorem shared_root_order (ha : State A) (hb : State B) (hc : State C) (hd : State D)
    (hn : 0 < n) (hf : sharedBlocks (binaryRows A B) (binaryRows C D) n m) :
    commonRoot A B ^ n ≤ commonRoot C D ^ m := by
  obtain ⟨κ,f,d,K,L,hk,hl,hs,h⟩ := hf
  exact kept_root_order ha hb hc hd hk hl ((positive_common_iff hk.1 hl.1).mpr hs) hn h

theorem shared_rate_upper (ha : State A) (hb : State B) (hc : State C) (hd : State D)
    (hne : C ≠ D) :
    rootRatio A B C D ∈ upperBounds
      (blockSlopes (sharedBlocks (binaryRows A B) (binaryRows C D))) := by
  rintro _ ⟨n,m,hn,h,rfl⟩
  exact (div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)).mpr
    (slope_from_mass (commonRoot_limit ha hb).1 (commonRoot_limit hc hd).1
      (commonRoot_lt hc hd hne) (shared_root_order ha hb hc hd hn h))

theorem shared_mass_linear {p q b : ℝ} (h : MassLaw p q b) (hn : 0 < n)
    (hf : sharedBlocks gapSource gapTarget n m) : (m:ℝ) ≤ traceSlope p q * n := by
  have hb := zero_lt_one.trans_le h.factor
  obtain ⟨hin,hout⟩ := maximalMass_bounds h
  have hp := (root_bracket (maximalMass_nonneg leftR_valid leftS_valid)
    (commonRoot_limit leftR_valid leftS_valid).2 h.pin h.qout hb).1 hin
  have hq := (root_bracket (maximalMass_nonneg rightR_valid rightS_valid)
    (commonRoot_limit rightR_valid rightS_valid).2 h.pin h.qout hb).2 hout
  have hw := shared_root_order leftR_valid leftS_valid rightR_valid rightS_valid hn hf
  exact slope_from_mass h.pin h.qout h.qsmall
    ((pow_le_pow_left₀ h.pin.le hp n).trans
      (hw.trans (pow_le_pow_left₀ (commonRoot_limit rightR_valid rightS_valid).1.le hq m)))

theorem shared_strict_gap :
    let F := sharedBlocks gapSource gapTarget
    let r := traceSlope betterP (1241/10000)
    r < 1/532 ∧ (∀ n m : ℕ, 0 < n → F n m → 532*m < n) ∧
      r ∈ upperBounds (blockSlopes F) ∧ (∀ a, EventuallyFloor F a → a ≤ r) := by
  have hs := slope_lt_inv midpoint_mass_law (by decide : 0 < 532) better_power
  have hu : traceSlope betterP (1241/10000) ∈
      upperBounds (blockSlopes (sharedBlocks gapSource gapTarget)) := by
    rintro _ ⟨n,m,hn,h,rfl⟩
    exact (div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)).mpr
      (shared_mass_linear midpoint_mass_law hn h)
  refine ⟨by simpa using hs, ?_, hu, fun _ h => eventual_le_block_bound hu h⟩
  intro n m hn hf
  have hm := (shared_mass_linear midpoint_mass_law hn hf).trans_lt
    (mul_lt_mul_of_pos_right hs (by exact_mod_cast hn : (0:ℝ) < n))
  rw [div_mul_eq_mul_div,one_mul] at hm
  have hi := (lt_div_iff₀ (by positivity)).mp hm
  rw [mul_comm] at hi
  exact_mod_cast hi

end QuantumCommon
