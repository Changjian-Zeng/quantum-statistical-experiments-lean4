import QuantumCommon.SingularPair
import QuantumCommon.PairRoot
import QuantumCommon.RootBracket
import QuantumCommon.KronMass

namespace QuantumCommon
open Matrix QCert Filter
open scoped ComplexOrder Kronecker
variable {I : Type} [Fintype I] {A B : Sq I}

theorem common_trace_tpow {c : ℝ} (hc : c ∈ commonTraces A B) (n : ℕ) :
    c^n ∈ commonTraces (tpow A n) (tpow B n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    change (1:ℝ) ∈ commonTraces (1 : Sq Unit) 1
    exact ⟨1, PosSemidef.one, by rw [sub_self]; exact PosSemidef.zero,
      by rw [sub_self]; exact PosSemidef.zero, by simp⟩
  | succ n ih =>
    rw [pow_succ']
    exact common_kron_mem (I := I) (κ := IxPow I n) hc ih

variable [DecidableEq I]

theorem psd_root_limit (ha : A.PosSemidef) (hb : B.PosSemidef) :
    Tendsto (fun n : ℕ => (maximalMass A B n) ^ (1 / (n:ℝ))) atTop (nhds (commonRoot A B)) := by
  obtain ⟨V,a,b,hv,h₁,h₂,ea,eb⟩ := exists_psd_pair ha hb
  obtain ⟨_,_,_,_,h⟩ := pair_root_formula hv h₁ h₂ ea eb
  exact h

theorem psd_root_nn (ha : A.PosSemidef) (hb : B.PosSemidef) : 0 ≤ commonRoot A B := by
  apply ge_of_tendsto' (psd_root_limit ha hb)
  exact fun n => Real.rpow_nonneg (psd_mass_nn ha hb n) _

theorem trace_le_root (ha : A.PosSemidef) (hb : B.PosSemidef) {c : ℝ}
    (hc : c ∈ commonTraces A B) : c ≤ commonRoot A B := by
  by_cases h : 0 < c
  · apply (root_bracket (psd_mass_nn ha hb) (psd_root_limit ha hb) h
      zero_lt_one zero_lt_one).1
    intro n
    rw [div_one]
    exact le_csSup ⟨_,subtrace_le⟩ (common_trace_tpow hc n)
  · exact (le_of_not_gt h).trans (psd_root_nn ha hb)

theorem psd_root_positive (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0 < commonRoot A B ↔ ∃ v, v ≠ 0 ∧ v ∈ LinearMap.range A.mulVecLin ∧
        v ∈ LinearMap.range B.mulVecLin := by
  rw [← positive_common_iff ha hb]
  constructor
  · intro h
    obtain ⟨V,a,b,hv,h₁,h₂,ea,eb⟩ := exists_psd_pair ha hb
    obtain ⟨s,_,he,_,_⟩ := pair_root_formula hv h₁ h₂ ea eb
    rw [he] at h
    by_contra hbad
    have hz : sSup (commonTraces A B) ≤ 0 := by
      apply csSup_le ⟨_, common_has_zero ha hb⟩
      exact fun c hc => le_of_not_gt (fun ht => hbad ⟨c,ht,hc⟩)
    have hu := (mask_compare hv h₁ h₂ ea eb).1.trans hz
    apply h.not_ge
    apply Finset.sum_nonpos
    intro i _
    have ht := Finset.single_le_sum
      (f := fun j => colMass V j * min (a j) (b j))
      (fun j _ => mul_nonneg (colMass_pos hv j).le (le_min (h₁ j) (h₂ j)))
      (Finset.mem_univ i)
    unfold sharedWeight
    split
    · rename_i hi
      exact ((mul_pos (colMass_pos hv i) (lt_min hi.1 hi.2)).not_ge (ht.trans hu)).elim
    · rw [zero_mul]
  · rintro ⟨c,hc,hm⟩
    exact hc.trans_le (trace_le_root ha hb hm)

end QuantumCommon
