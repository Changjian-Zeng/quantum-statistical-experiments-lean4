import QuantumCommon.AltAsymptotic

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


open Real
variable {N : ℕ}

theorem altDen_bound {q : ℚ} (hq : -1 < (q:ℝ)) (hd : q.den ≤ N) :
    -(q:ℝ) ≤ 1 - 1/(N:ℝ) := by
  have hp : 0 < (q.den:ℝ) := by exact_mod_cast q.den_pos
  rw [Rat.cast_def,lt_div_iff₀ hp] at hq
  have hh : -q.num + 1 ≤ (q.den:ℤ) := by
    apply Int.lt_iff_add_one_le.mp
    exact_mod_cast (by linarith : -(q.num:ℝ) < (q.den:ℝ))
  have hn : (q.den:ℝ) ≤ N := by exact_mod_cast hd
  have he := one_div_le_one_div_of_le hp hn
  apply le_trans _ (sub_le_sub_left he 1)
  rw [Rat.cast_def,← neg_div,le_sub_iff_add_le,← add_div,div_le_one hp]
  exact_mod_cast hh

def altLeftPoint (N : ℕ) : ℚ := -(((N-1:ℕ):ℚ)/N)

theorem altLeft_den (hN : 2 ≤ N) : (altLeftPoint N).den = N := by
  have hh : (0:ℤ) < N := by omega
  have hg : ((-((N-1:ℕ):ℤ)).natAbs).Coprime (N:ℤ).natAbs := by
    simp only [Int.natAbs_neg,Int.natAbs_natCast]
    rw [Nat.coprime_self_sub_left (by omega : 1 ≤ N)]
    exact Nat.coprime_one_left _
  have he := Rat.den_div_eq_of_coprime hh hg
  push_cast at he
  rw [neg_div] at he
  exact_mod_cast he

theorem altLeft_mem (hN : 2 ≤ N) : altLeftPoint N ∈ winNetNat N :=
  Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨N-1,Finset.mem_Ico.mpr (by omega),rfl⟩))

theorem altLeft_value (hN : 2 ≤ N) :
    -(altLeftPoint N : ℝ) = 1 - 1/(N:ℝ) := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  unfold altLeftPoint
  push_cast [Nat.cast_sub (show 1 ≤ N by omega)]
  rw [neg_neg,sub_div,div_self hp.ne']

end QuantumCommon
