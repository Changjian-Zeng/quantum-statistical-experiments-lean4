import CatRates

namespace LinearPreparation
open Matrix QuantumCommon QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder

theorem calibrated_state {T G : Type} [Fintype T] [Nonempty T] [DecidableEq T] [Fintype G] [DecidableEq G]
    {K : T → Sq G} (hk : ∀ i, IsQuantumState (K i))
    {c e : ℝ} (he : 0 ≤ e)
    (hsmall : (Fintype.card T : ℝ) * (4 * e) * c ≤ 1)
    (dom : ∀ i j, K i ≤ (c : ℂ) • K j) (R : T → T → ℝ)
    (hs : ∀ i, ∑ j, R i j = 1)
    (hl : ∀ i j, -(4 * e) ≤ R i j - (if i = j then 1 else 0)) (i : T) :
    IsQuantumState (∑ j, (R i j : ℂ) • K j) := by
  constructor
  · let M (j : T) := R i j • K j - (if i = j then K j else 0) + (4 * e * c) • K i
    have hp (j : T) : (M j).PosSemidef := by
      have ha : 0 ≤ R i j - (if i = j then 1 else 0) + 4 * e := by linarith [hl i j]
      have hb : (c • K i - K j).PosSemidef := by
        rw [← Complex.coe_smul]
        exact Matrix.le_iff.mp (dom j i)
      have h := ((hk j).1.smul ha).add (hb.smul (show 0 ≤ 4 * e by positivity))
      rw [add_smul, sub_smul, smul_sub, smul_smul, ite_smul, one_smul, zero_smul] at h
      unfold M
      convert h using 1
      abel
    have ht := Matrix.posSemidef_sum Finset.univ (fun j _ => hp j)
    have hh := ht.add ((hk i).1.smul (sub_nonneg.mpr hsmall))
    simp only [M, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul] at hh
    simp only [Complex.coe_smul]
    rw [← mul_assoc, sub_smul, one_smul] at hh
    convert hh using 1
    abel
  simp only [Matrix.trace_sum, Matrix.trace_smul, (hk _).2, smul_eq_mul, mul_one,
    ← Complex.ofReal_sum, hs, Complex.ofReal_one]

end LinearPreparation
