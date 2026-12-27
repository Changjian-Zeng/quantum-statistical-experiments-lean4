import AcoCSignal
import AcoCPosition

namespace ArithmeticCriticalObstruction
open Finset

open Matrix QuantumCommon BlockDiagMemory QCert
variable {n k : ℕ} {u v : ℝ}

theorem block_not_irrational (hu : 1 < u) (hv : 0 < v) (hn : 0 < n)
    (h : plainBlocks (src u v) (tgt u v) n n) :
    ¬ Irrational (Real.log v / Real.log u) := by
  obtain ⟨x,i,j,hj,hij,h1,h2⟩ := block_signal hu hv h n le_rfl
  have hH : 0 < Real.log 5 / Real.log u := div_pos (Real.log_pos (by norm_num)) (Real.log_pos hu)
  have he : j = n + i := by
    have he' : (j:ℝ) = n + (i:ℝ) := by
      apply mul_right_cancel₀ hH.ne'
      linarith
    exact_mod_cast he'
  have hi : i = 0 := by omega
  rw [hi,Nat.cast_zero,zero_mul,add_zero] at h1
  exact full_witness_rational hn x h1 (by omega)

theorem positive_fraction {t : ℝ} (ht : 0 < t) (h : ¬ Irrational t) :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ p.Coprime q ∧ (p:ℝ)/q = t := by
  obtain ⟨r,hr⟩ : ∃ r : ℚ, (r:ℝ) = t := not_not.mp h
  have hpos : 0 < r.num := Rat.num_pos.mpr (Rat.cast_pos (K := ℝ) |>.mp (hr.symm ▸ ht))
  refine ⟨r.num.natAbs,r.den,by omega,r.den_pos,r.reduced,?_⟩
  rw [← hr,Rat.cast_def,← Int.cast_natCast,Int.natAbs_of_nonneg hpos.le]

theorem block_necessary (hu : 1 < u) (hv : 0 < v) (hn : 0 < n)
    (ht : 0 < Real.log v / Real.log u) (hH : Irrational (Real.log 5 / Real.log u))
    (h : plainBlocks (src u v) (tgt u v) n n) :
    ∃ p q : ℕ, 0 < q ∧ p.Coprime q ∧ (p:ℝ)/q = Real.log v / Real.log u ∧ feasible p q n := by
  obtain ⟨p,q,hp,hq,hc,he⟩ := positive_fraction ht (block_not_irrational hu hv hn h)
  refine ⟨p,q,hq,hc,he,feasible_of_positions hH hq hp hc ?_⟩
  intro k hk
  obtain ⟨x,i,j,_,hj,h1,h2⟩ := block_signal hu hv h k hk
  rw [he]
  exact ⟨x,i,j,h1,h2,hj⟩

end ArithmeticCriticalObstruction
