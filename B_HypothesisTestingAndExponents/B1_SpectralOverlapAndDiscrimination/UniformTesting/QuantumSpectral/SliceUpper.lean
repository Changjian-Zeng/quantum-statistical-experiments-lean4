import QuantumSpectral.SliceBridgePSD

/-! Strict cuts of the upper root limit for compact positive semidefinite families. -/
namespace QuantumSpectral
open Matrix Filter
open scoped MatrixOrder ComplexOrder

private theorem root_eventual {L : ℕ → ℝ} (nn : ∀ n, 0 ≤ L n) {q v C : ℝ} {k : ℕ}
    (hq : 0 < q) (hv : q^2 < v)
    (h : ∀ n : ℕ, 0 < n → L n ≤ C*((n:ℝ)+1)^k*q^(2*n)) :
    ∀ᶠ n : ℕ in atTop, (L n)^(1/(n:ℝ)) ≤ v := by
  filter_upwards [eventually_gt_atTop (0:ℕ),eventual_power_le (pow_pos hq 2) hv k C]
    with n hn le
  have b := h n hn
  rw [pow_mul] at b
  rw [one_div]
  exact (Real.rpow_le_rpow (nn n) (b.trans le) (by positivity : 0 ≤ (n:ℝ)⁻¹)).trans_eq
    (Real.pow_rpow_inv_natCast ((sq_nonneg _).trans hv.le) hn.ne')

theorem limsup_iff_polynomial {L : ℕ → ℝ} (nn : ∀ n, 0 ≤ L n)
    (bounded : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => (L n)^(1/(n:ℝ))))
    {c : ℝ} (hc : 0 < c) :
    limsup (fun n : ℕ => (L n)^(1/(n:ℝ))) atTop < c^2 ↔
      ∃ q : ℝ, 0 < q ∧ q < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ n : ℕ, 0 < n →
        L n ≤ C*((n:ℝ)+1)^k*q^(2*n) := by
  constructor
  · intro lt
    obtain ⟨v,hv,vc⟩ := exists_between (max_lt (pow_pos hc 2) lt)
    have vp := (max_lt_iff.mp hv).1
    let q := Real.sqrt v
    have qp : 0 < q := Real.sqrt_pos.mpr vp
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      (eventually_lt_of_limsup_lt (max_lt_iff.mp hv).2 bounded)
    obtain ⟨D,hD⟩ := ((Set.finite_Iio N).image (fun n => L n / q^(2*n))).bddAbove
    refine ⟨q,qp,(Real.sqrt_lt' hc).mpr vc,max 1 D,lt_max_of_lt_left one_pos,0,fun n hn => ?_⟩
    rw [pow_zero,mul_one]
    rcases lt_or_ge n N with h|h
    · exact (div_le_iff₀ (by positivity)).mp
        ((hD (Set.mem_image_of_mem _ h)).trans (le_max_right _ _))
    have g : (L n)^(1/(n:ℝ)) < v := hN n h
    rw [one_div] at g
    have j := pow_le_pow_left₀ (Real.rpow_nonneg (nn n) _) g.le n
    rw [Real.rpow_inv_natCast_pow (nn n) hn.ne'] at j
    rw [pow_mul,show q^2 = v by exact Real.sq_sqrt vp.le]
    exact j.trans (le_mul_of_one_le_left (pow_nonneg vp.le n) (le_max_left _ _))
  · rintro ⟨q,hq,lt,C,_,k,h⟩
    obtain ⟨v,hv,vc⟩ := exists_between (pow_lt_pow_left₀ lt hq.le (by decide : 2 ≠ 0))
    have lower : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ => (L n)^(1/(n:ℝ))) :=
      isBoundedUnder_of_eventually_ge
        (Eventually.of_forall (fun n => Real.rpow_nonneg (nn n) _))
    exact lt_of_le_of_lt (limsup_le_of_le lower.isCoboundedUnder_le
      (root_eventual nn hq hv h)) vc

variable {m : ℕ} {S R : Set (Space m)}
  (ks : IsCompact S) (kr : IsCompact R) (ns : S.Nonempty) (nr : R.Nonempty)
  (hs : ∀ X ∈ S, X.PosSemidef) (hr : ∀ Y ∈ R, Y.PosSemidef) (d r : ℝ)
include ks kr ns nr hs hr

theorem blockLoss_nonneg_psd (n : ℕ) : 0 ≤ blockLoss S R d r n := by
  have k := block_optimal_psd ks kr ns nr hs hr d r n
  rw [← left_root_psd S hs,← right_root_psd R hr] at k
  exact (test_poly (ns.image _) (nr.image _) k).1

theorem rootBound_psd :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => (blockLoss S R d r n)^(1/(n:ℝ))) := by
  obtain ⟨M,hM,top⟩ := slice_trace_bound (root_compact_psd d ks hs) (root_compact_psd r kr hr)
  have h (n : ℕ) : Decomposes (leftDomain (rootAt d '' S)) (rightDomain (rootAt r '' R))
      n (1*((n:ℝ)+1)^0*M^n) := by
    refine ⟨_,homogeneous_zero m n,?_,?_⟩
    · intro Z _
      rw [norm_zero]
      positivity
    · intro Z hz
      rw [sub_zero,norm_pow,pow_zero,one_mul,one_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (top Z (.inr hz)) n
  exact isBoundedUnder_of_eventually_le (root_eventual
    (blockLoss_nonneg_psd ks kr ns nr hs hr d r) hM
    (lt_add_one (M^2)) (fun n _ => split_to_loss_psd ns nr hs hr 0 n (h n)))

theorem limsup_iff_lossBound_psd {c : ℝ} (hc : 0 < c) :
    limsup (fun n : ℕ => (blockLoss S R d r n)^(1/(n:ℝ))) atTop < c^2 ↔
      ∃ q : ℝ, 0 < q ∧ q < c ∧ LossBound S R d r q :=
  limsup_iff_polynomial (blockLoss_nonneg_psd ks kr ns nr hs hr d r)
    (rootBound_psd ks kr ns nr hs hr d r) hc

end QuantumSpectral

#print axioms QuantumSpectral.limsup_iff_polynomial
#print axioms QuantumSpectral.blockLoss_nonneg_psd
#print axioms QuantumSpectral.rootBound_psd
#print axioms QuantumSpectral.limsup_iff_lossBound_psd
