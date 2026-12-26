import QuantumSpectral.SliceUpper

/-! Lower root cuts and a convergence criterion requiring no invertibility. -/
namespace QuantumSpectral
open Matrix Filter
open scoped MatrixOrder ComplexOrder Topology

theorem liminf_iff_frequent {L : ℕ → ℝ} (nn : ∀ n, 0 ≤ L n)
    (bounded : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => (L n)^(1/(n:ℝ))))
    {c : ℝ} (hc : 0 < c) :
    liminf (fun n : ℕ => (L n)^(1/(n:ℝ))) atTop < c^2 ↔
      ∃ q : ℝ, 0 < q ∧ q < c ∧ ∃ᶠ n : ℕ in atTop, L n ≤ q^(2*n) := by
  constructor
  · intro lt
    obtain ⟨v,hv,vc⟩ := exists_between (max_lt (pow_pos hc 2) lt)
    have vp := (max_lt_iff.mp hv).1
    have g := frequently_lt_of_liminf_lt bounded.isCoboundedUnder_ge (max_lt_iff.mp hv).2
    refine ⟨Real.sqrt v,Real.sqrt_pos.mpr vp,(Real.sqrt_lt' hc).mpr vc,?_⟩
    refine (g.and_eventually (eventually_gt_atTop (0:ℕ))).mono ?_
    rintro n ⟨h,hn⟩
    rw [one_div] at h
    have b := pow_le_pow_left₀ (Real.rpow_nonneg (nn n) _) h.le n
    rw [Real.rpow_inv_natCast_pow (nn n) hn.ne'] at b
    rwa [pow_mul,Real.sq_sqrt vp.le]
  · rintro ⟨q,hq,lt,h⟩
    have lower : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ => (L n)^(1/(n:ℝ))) :=
      isBoundedUnder_of_eventually_ge
        (Eventually.of_forall (fun n => Real.rpow_nonneg (nn n) _))
    refine lt_of_le_of_lt (liminf_le_of_frequently_le ?_ lower)
      (pow_lt_pow_left₀ lt hq.le (by decide : 2 ≠ 0))
    refine (h.and_eventually (eventually_gt_atTop (0:ℕ))).mono ?_
    rintro n ⟨h,hn⟩
    rw [pow_mul] at h
    rw [one_div]
    exact (Real.rpow_le_rpow (nn n) h (by positivity : 0 ≤ (n:ℝ)⁻¹)).trans_eq
      (Real.pow_rpow_inv_natCast (sq_nonneg _) hn.ne')

theorem converges_iff_root_cuts {u : ℕ → ℝ} (nn : ∀ n, 0 ≤ u n)
    (bounded : IsBoundedUnder (· ≤ ·) atTop u) :
    (∃ v : ℝ, Tendsto u atTop (𝓝 v)) ↔
      ∀ c : ℝ, 0 < c → (liminf u atTop < c^2 ↔ limsup u atTop < c^2) := by
  constructor
  · rintro ⟨v,h⟩ c _
    rw [h.liminf_eq,h.limsup_eq]
  · intro h
    have lower : IsBoundedUnder (· ≥ ·) atTop u :=
      isBoundedUnder_of_eventually_ge (Eventually.of_forall nn)
    have a := liminf_le_limsup bounded lower
    have nn' : 0 ≤ liminf u atTop :=
      le_liminf_of_le bounded.isCoboundedUnder_ge (Eventually.of_forall nn)
    have eq : liminf u atTop = limsup u atTop := by
      apply a.eq_or_lt.resolve_right
      intro lt
      have pos := nn'.trans_lt lt
      have g := h (Real.sqrt (limsup u atTop)) (Real.sqrt_pos.mpr pos)
      rw [Real.sq_sqrt pos.le] at g
      exact lt_irrefl _ (g.mp lt)
    exact ⟨_,tendsto_of_liminf_eq_limsup eq rfl bounded lower⟩

variable {m : ℕ} {S R : Set (Space m)}
  (ks : IsCompact S) (kr : IsCompact R) (ns : S.Nonempty) (nr : R.Nonempty)
  (hs : ∀ X ∈ S, X.PosSemidef) (hr : ∀ Y ∈ R, Y.PosSemidef) (d r : ℝ)
include ks kr ns nr hs hr

theorem liminf_iff_frequent_psd {c : ℝ} (hc : 0 < c) :
    liminf (fun n : ℕ => (blockLoss S R d r n)^(1/(n:ℝ))) atTop < c^2 ↔
      ∃ q : ℝ, 0 < q ∧ q < c ∧ ∃ᶠ n : ℕ in atTop, blockLoss S R d r n ≤ q^(2*n) :=
  liminf_iff_frequent (blockLoss_nonneg_psd ks kr ns nr hs hr d r)
    (rootBound_psd ks kr ns nr hs hr d r) hc

theorem root_converges_iff_psd :
    (∃ v : ℝ, Tendsto (fun n : ℕ => (blockLoss S R d r n)^(1/(n:ℝ))) atTop (𝓝 v)) ↔
      ∀ c : ℝ, 0 < c →
        ((∃ q : ℝ, 0 < q ∧ q < c ∧ ∃ᶠ n : ℕ in atTop, blockLoss S R d r n ≤ q^(2*n)) ↔
          ∃ q : ℝ, 0 < q ∧ q < c ∧ LossBound S R d r q) := by
  rw [converges_iff_root_cuts
    (fun n => Real.rpow_nonneg (blockLoss_nonneg_psd ks kr ns nr hs hr d r n) _)
    (rootBound_psd ks kr ns nr hs hr d r)]
  exact forall_congr' fun c => forall_congr' fun hc => iff_congr
    (liminf_iff_frequent_psd ks kr ns nr hs hr d r hc)
    (limsup_iff_lossBound_psd ks kr ns nr hs hr d r hc)

end QuantumSpectral

#print axioms QuantumSpectral.liminf_iff_frequent
#print axioms QuantumSpectral.converges_iff_root_cuts
#print axioms QuantumSpectral.liminf_iff_frequent_psd
#print axioms QuantumSpectral.root_converges_iff_psd
