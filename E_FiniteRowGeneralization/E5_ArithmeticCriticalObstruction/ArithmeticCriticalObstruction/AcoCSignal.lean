import AcoCLevel
import AcoFBlock

namespace ArithmeticCriticalObstruction
open Finset

open Matrix QuantumCommon BlockDiagMemory QCert
variable {n k : ℕ} {u v : ℝ}

theorem test_signal (n k : ℕ) :
    tensorPowerMat (basic true) n (testSite n k false) (testSite n k true) ≠ 0 := by
  rw [tensorPowerMat_apply]
  refine prod_ne_zero_iff.mpr fun i _ => ?_
  by_cases hi : i.val < k
  · simp [testSite,hi,basic,chip,amp,retain_bounds.1.ne']
  · simp [testSite,hi,basic_diag]

theorem one_signal (a b : Site) (h : (basic false) a b ≠ 0) :
    a.1 = b.1 ∧
    ((if b.2 then 1 else 0) + (if a.1 = special then 1 else 0) : ℕ) ≤
      (if a.2 then 1 else 0) + 1 := by
  have he : a.1 = b.1 := by
    by_contra he
    simp [basic,he] at h
  refine ⟨he,?_⟩
  by_cases hs : a.1 = special
  · have hb : a.2 = b.2 := by
      by_contra hb
      simp [basic,chip,hb,amp,hs,← he] at h
    rw [hb]
    split_ifs <;> omega
  · split_ifs <;> omega

theorem site_signal (a b : Fin n → Site) (h : tensorPowerMat (basic false) n a b ≠ 0) :
    siteFlags a = siteFlags b ∧ siteBits b ≤ siteBits a + free (siteFlags a) := by
  rw [tensorPowerMat_apply] at h
  have hh (i) := one_signal _ _ (prod_ne_zero_iff.mp h i (mem_univ i))
  have he := sum_le_sum (s := univ) (fun i _ => (hh i).2)
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at he
  refine ⟨funext (fun i => (hh i).1),?_⟩
  have hz := free_add (siteFlags a)
  rw [spots_sum] at hz
  unfold siteBits
  unfold siteFlags at *
  omega

theorem block_signal (hu : 1 < u) (hv : 0 < v) (h : plainBlocks (src u v) (tgt u v) n n)
    (k : ℕ) (hk : k ≤ n) :
    ∃ (x : Word n) (i j : ℕ), j ≤ n ∧ j ≤ i+free x ∧
      weight (Real.log v/Real.log u) x + i*(Real.log 5/Real.log u) = k*(Real.log v/Real.log u) ∧
      weight (Real.log v/Real.log u) x + j*(Real.log 5/Real.log u) =
        k*(Real.log v/Real.log u) + k*(Real.log 5/Real.log u) := by
  obtain ⟨a,b,hs,ha,hb⟩ := f_block (X := src u v) (Y := tgt u v)
    (level u v) (level_pos (zero_lt_one.trans hu) hv) rfl rfl (basic_pd false)
    (fun i => (basic_diag false i).trans (basic_diag true i).symm)
    h _ _ (test_signal n k)
  obtain ⟨he,hc⟩ := site_signal a b hs
  have h1 := level_product_match hu hv _ _ ha.symm
  have h2 := level_product_match hu hv _ _ hb.symm
  rw [test_weight _ hk,(test_bits hk).1,Nat.cast_zero,zero_mul,add_zero] at h1
  rw [← he,test_weight _ hk,(test_bits hk).2] at h2
  exact ⟨siteFlags a,siteBits a,siteBits b,site_bits_le _,hc,h1,h2⟩

end ArithmeticCriticalObstruction
