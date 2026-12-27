import ChCountBase

namespace ChebyshevSelector
open Finset

variable {D M : Type*} [DecidableEq D] [AddCommMonoid M] [Module ℝ M]
  {K L g : ℕ} {A I U : Finset D}

theorem count_piece (hK : K ≤ I.card) (ha : A.card ≤ K) (B : M) (w r : ℝ)
    (hw : A.card ≤ U.card →
      ((U.card-A.card).choose (K-A.card) : ℝ) * w = (I.card.choose K : ℝ) * r) :
    (I.card.choose K : ℝ)⁻¹ •
      (∑ J ∈ U.powersetCard K, if A ⊆ J then w • B else 0) =
      if A ⊆ U then r • B else 0 := by
  rw [← sum_filter]
  by_cases hu : A ⊆ U
  · have hp : (I.card.choose K : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hK).ne'
    rw [ite_eq_left hu,sum_const,count_multiplicity ha hu,← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul _ w B,hw (card_le_card hu),smul_smul,inv_mul_cancel_left₀ hp]
  rw [ite_eq_right hu,count_missed hu,sum_empty,smul_zero]

theorem count_cancel (hu : U ⊆ I) (hK : K ≤ I.card) (hg : L+g ≤ K)
    (p : ℕ → ℝ) (c : ℕ → ℕ → ℝ) (w : ℕ → ℕ → ℕ → ℝ)
    (hw : ∀ s, s < L → ∀ q, 1 ≤ q → q ≤ g → ∀ t, s+q ≤ t →
      ((t-(s+q)).choose (K-(s+q)) : ℝ) * w s q t = (I.card.choose K : ℝ) * p t * c s t)
    (B : Finset D × Finset D → M) :
    (I.card.choose K : ℝ)⁻¹ • (∑ J ∈ U.powersetCard K,
      ∑ d ∈ countPairs J L g, w d.1.card d.2.card U.card • B d) =
    ∑ d ∈ countPairs I L g, if d.1 ∪ d.2 ⊆ U then
      (p U.card * c d.1.card U.card) • B d else 0 := by
  have he (J : Finset D) (hj : J ∈ U.powersetCard K) :
      (∑ d ∈ countPairs J L g, w d.1.card d.2.card U.card • B d) =
      ∑ d ∈ countPairs I L g, if d.1 ∪ d.2 ⊆ J then
        w d.1.card d.2.card U.card • B d else 0 := by
    rw [count_filter ((mem_powersetCard.mp hj).1.trans hu),sum_filter]
  rw [sum_congr rfl he,sum_comm,smul_sum]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨_,hd,hs,hq,hg'⟩ := count_mem.mp hd
  have ha := card_union_of_disjoint hd
  refine count_piece hK (by rw [ha]; omega) _ _ _ ?_
  rw [ha,← mul_assoc]
  exact hw _ hs _ hq hg' _

theorem count_total {V : Type*} [AddCommGroup V] [Module ℝ V]
    (hu : U ⊆ I) (hK : K ≤ I.card) (hg : L+g ≤ K)
    (p : ℕ → ℝ) (c : ℕ → ℕ → ℝ) (w : ℕ → ℕ → ℕ → ℝ)
    (hp : p U.card = 1 - (U.card.choose K : ℝ) / I.card.choose K)
    (hw : ∀ s, s < L → ∀ q, 1 ≤ q → q ≤ g → ∀ t, s+q ≤ t →
      ((t-(s+q)).choose (K-(s+q)) : ℝ) * w s q t = (I.card.choose K : ℝ) * p t * c s t)
    (B : Finset D × Finset D → V) (E : V) :
    (p U.card • E + ∑ d ∈ countPairs I L g, if d.1 ∪ d.2 ⊆ U then
        (p U.card * c d.1.card U.card) • B d else 0) +
      (I.card.choose K : ℝ)⁻¹ • (∑ J ∈ U.powersetCard K,
        (E - ∑ d ∈ countPairs J L g, w d.1.card d.2.card U.card • B d)) = E := by
  rw [sum_sub_distrib,smul_sub,count_cancel hu hK hg p c w hw B,sum_const,
    card_powersetCard,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  rw [hp,div_eq_mul_inv,mul_comm (U.card.choose K : ℝ),sub_smul,one_smul]
  abel

end ChebyshevSelector
