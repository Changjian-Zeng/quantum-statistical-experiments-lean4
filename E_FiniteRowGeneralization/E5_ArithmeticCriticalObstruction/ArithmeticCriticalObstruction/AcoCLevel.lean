import AcoLog
import AcoCWord

namespace ArithmeticCriticalObstruction
open Finset

open Matrix QuantumCommon BlockDiagMemory QCert
variable {n k : ℕ} {u v : ℝ}

def siteFlags (x : Fin n → Site) : Word n := fun i => (x i).1

def siteBits (x : Fin n → Site) : ℕ := ∑ i, if (x i).2 then 1 else 0

theorem site_bits_le (x : Fin n → Site) : siteBits x ≤ n := by
  unfold siteBits
  refine (sum_le_sum (g := fun _ => 1) (fun i _ => ?_)).trans (by simp)
  split <;> decide

theorem level_product_log (h : 1 < u) (hv : 0 < v) (a : Fin n → Site) :
    Real.log (∏ i, level u v (a i)) =
      n * Real.log (gain u v) - Real.log u *
      (weight (Real.log v / Real.log u) (siteFlags a) + siteBits a * (Real.log 5 / Real.log u)) := by
  have hu : 0 < u := zero_lt_one.trans h
  rw [Real.log_prod (fun i _ => (level_pos hu hv (a i)).ne')]
  simp only [log_level hu hv h,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum,sum_add_distrib,weight,siteFlags,siteBits,Nat.cast_sum,Nat.cast_ite,
    Nat.cast_one,Nat.cast_zero,Finset.sum_mul,ite_mul,zero_mul,one_mul]

theorem level_product_match (h : 1 < u) (hv : 0 < v) (a b : Fin n → Site)
    (he : (∏ i, level u v (a i)) = ∏ i, level u v (b i)) :
    weight (Real.log v / Real.log u) (siteFlags a) + siteBits a * (Real.log 5 / Real.log u) =
    weight (Real.log v / Real.log u) (siteFlags b) + siteBits b * (Real.log 5 / Real.log u) := by
  have hh := congrArg Real.log he
  rw [level_product_log h hv,level_product_log h hv] at hh
  exact mul_left_cancel₀ (Real.log_pos h).ne' (sub_right_injective hh)

def testSite (n k : ℕ) (b : Bool) (i : Fin n) : Site :=
  if i.val < k then (special,b) else ((false,false),false)

theorem test_weight (t : ℝ) (hk : k ≤ n) (b : Bool) :
    weight t (siteFlags (testSite n k b)) = k*t := by
  have he : siteFlags (testSite n k b) = packed n 0 k := by
    funext i
    by_cases hi : i.val < k <;> simp [siteFlags,testSite,hi,packed,special]
  obtain ⟨ha,hb,_⟩ := packed_counts (Nat.zero_le n) hk
  rw [he,weight_eq,ha,hb,Nat.cast_zero,zero_add,mul_comm]

theorem test_bits (hk : k ≤ n) :
    siteBits (testSite n k false) = 0 ∧ siteBits (testSite n k true) = k := by
  have h (i : Fin n) (b : Bool) : (testSite n k b i).2 = if i.val < k then b else false := by
    simp [testSite,apply_ite Prod.snd]
  constructor
  · simp [siteBits,h]
  · simpa [siteBits,h] using prefix_sum hk

end ArithmeticCriticalObstruction
