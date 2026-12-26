import QuantumCommon.OrderSourceFloorBase

/-! Dropping a single input gains a strict block-rate margin. Repetition
and discarding cover every sufficiently large length, not only multiples. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory Real Filter
open scoped ComplexOrder
set_option maxHeartbeats 1200000
variable {I : Type} [Fintype I] [DecidableEq I] {A B : Sq I}
    {n m : ℕ} {x y t : ℝ}

theorem strict_order_floor (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hn : 0 < n) (hm : 0 < m)
    (he : (n:ℝ)*log (x/y) = m*t) (hg : x^n < commonRoot A (tiltRow B t)^m) :
    EventuallyFloor (plainBlocks (crossPair x y) (binaryRows A B)) ((m:ℝ)/n) := by
  have h := strict_mass_loss hx.1 ha.1 (tiltRow_psd hb.1 t) hm hg (lt_min hx.1 hy.1)
  obtain ⟨k,hk,hk'⟩ := ((eventually_gt_atTop (1:ℕ)).and h).exists
  have hkn : 1 < k*n := hk.trans_le (Nat.le_mul_of_pos_right k hn)
  have ek : ((k*n:ℕ):ℝ)*log (x/y) = ((k*m:ℕ):ℝ)*t := by
    rw [Nat.cast_mul,Nat.cast_mul,mul_assoc,he,mul_assoc]
  have hblock := floor_mass_to_block hx hy ha hb (show 0 < k*n by omega) ek hk'.le
  have hstable : BlockStable (plainBlocks (crossPair x y) (binaryRows A B)) := by
    apply plain_stable
    · intro i
      fin_cases i
      · exact (crossLeft_state ⟨hx.1.le,hx.2⟩).2
      · exact (crossRight_state ⟨hy.1.le,hy.2⟩).2
    · intro i
      fin_cases i
      · exact ha.2
      · exact hb.2
  have hpos : 0 < k*n-1 := by omega
  refine eventual_of_better_block hstable hpos hblock (by positivity) ?_
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hp : (0:ℝ) < ↑(k*n-1:ℕ) := by exact_mod_cast hpos
  rw [div_lt_div_iff₀ hn' hp,Nat.cast_sub hkn.le,Nat.cast_one,Nat.cast_mul,Nat.cast_mul]
  linarith

end QuantumCommon
