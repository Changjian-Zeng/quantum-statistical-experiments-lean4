import QuantumSpectral.SliceDirectPSD

/-! Uniformly exponential loss with the two time quantifiers kept distinct. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder
variable {m : ℕ} {S R : Set (Space m)}
variable {I J : Type} [Nonempty I] [Nonempty J]

private theorem frequentRecover (X : I → Space m) (Y : J → Space m) {n : ℕ}
    {d r ε c : ℝ} (hs : IsPositiveFamily (blockRows (range X) d n))
    (hr : IsPositiveFamily (blockRows (range Y) r n))
    (permit : Allows (blockRows (range X) d n) (blockRows (range Y) r n) c)
    (small : scale ε n * c ≤ 1) :
    ∃ T : Space (m^n), Eff T ∧
      (∀ i, scale (ε+d) n * (repeated X n i * (1-T)).trace.re ≤ 1) ∧
      (∀ j, scale (ε+r) n * (repeated Y n j * T).trace.re ≤ 1) := by
  obtain ⟨T,ht,h⟩ := permit
  obtain ⟨i₀⟩ := ‹Nonempty I›
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have left (i : I) : (scale d n : ℂ) • repeated X n i ∈ blockRows (range X) d n :=
    ⟨_, ⟨i,rfl⟩, rfl⟩
  have right (j : J) : (scale r n : ℂ) • repeated Y n j ∈ blockRows (range Y) r n :=
    ⟨_, ⟨j,rfl⟩, rfl⟩
  refine ⟨T,ht,fun i => ?_,fun j => ?_⟩
  · have l := (le_add_of_nonneg_right (trace_pair (hr _ (right j₀)) ht.1)).trans
      (h _ (left i) _ (right j₀))
    simp only [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at l
    rw [scale_plus, mul_assoc]
    exact (mul_le_mul_of_nonneg_left l (scale_pos ε n).le).trans small
  · have l := (le_add_of_nonneg_left (trace_pair (hs _ (left i₀)) ht.2)).trans
      (h _ (left i₀) _ (right j))
    simp only [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at l
    rw [scale_plus, mul_assoc]
    exact (mul_le_mul_of_nonneg_left l (scale_pos ε n).le).trans small


variable {X : I → Space m} {Y : J → Space m}
  (kx : IsCompact (range X)) (ky : IsCompact (range Y))
  (hx : ∀ i, (X i).PosSemidef) (hy : ∀ j, (Y j).PosSemidef)

include kx ky hx hy

theorem occ_loss_psd (o : Bool) (d r : ℝ) :
    (d:EReal) < compactRate X Y o r ↔
      ∃ q : ℝ, 0 < q ∧ q < 1 ∧ Occ o (fun n =>
        blockLoss (range X) (range Y) d r n ≤ q^(2*n)) := by
  rw [compact_lt kx ky o d r]
  have hs : ∀ H ∈ range X, H.PosSemidef := forall_mem_range.mpr hx
  have hr : ∀ G ∈ range Y, G.PosSemidef := forall_mem_range.mpr hy
  have ps (n : ℕ) : IsPositiveFamily (blockRows (range X) d n) := by
    rw [← left_root_psd _ hs]
    exact positive_left _ n
  have pr (n : ℕ) : IsPositiveFamily (blockRows (range Y) r n) := by
    rw [← right_root_psd _ hr]
    exact positive_right _ n
  constructor
  · intro h
    obtain ⟨ε,he,ok⟩ := scaled_rows X Y h
    have lo := Real.exp_pos (-ε/2)
    have hi : Real.exp (-ε/2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    obtain ⟨q,hq,h1⟩ := exists_between hi
    have lt : Real.exp (-ε) < q^2 := by
      have e : Real.exp (-ε/2)^2 = Real.exp (-ε) := by
        rw [pow_two,← Real.exp_add,add_halves]
      rw [← e]
      nlinarith
    have ev := eventual_power_le (Real.exp_pos _) lt 0 2
    refine ⟨q,lo.trans hq,h1,(ok.and_eventually ev).mono ?_⟩
    intro n hn
    have h := Allows.loss_le (ps n) (pr n) ((range_nonempty X).image _)
      ((range_nonempty Y).image _) hn.1
    apply h.trans
    simpa only [scale,Real.exp_nat_mul,pow_zero,mul_one,pow_mul] using hn.2
  · rintro ⟨q,hq,hu,ok⟩
    have sq : q^2 < 1 := by nlinarith
    obtain ⟨ε,he,small⟩ := absorb_powers (pow_pos hq 2) sq 0 1
    let good (n : ℕ) := scale ε n * blockLoss (range X) (range Y) d r n ≤ 1
    have success : Occ o good := by
      apply (ok.and_eventually small).mono
      intro n h
      apply (mul_le_mul_of_nonneg_left h.1 (scale_pos ε n).le).trans
      simpa only [pow_zero,one_mul,pow_mul] using h.2
    have test (n : ℕ) : ∃ T : Space (m^n), Eff T ∧
        (good n → ∀ i, scale (ε+d) n * (repeated X n i * (1-T)).trace.re ≤ 1) ∧
        (∀ j, scale (ε+r) n * (repeated Y n j * T).trace.re ≤ 1) := by
      by_cases hn : good n
      · have allow := block_optimal_psd kx ky (range_nonempty X) (range_nonempty Y) hs hr d r n
        obtain ⟨T,ht,l,b⟩ := frequentRecover X Y (ps n) (pr n) allow hn
        exact ⟨T,ht,fun _ => l,b⟩
      · exact ⟨0,⟨PosSemidef.zero,by rw [sub_zero]; exact PosSemidef.one⟩,
          fun h => (hn h).elim,fun _ => by simp⟩
    choose T ht l b using test
    exact ⟨T,ht,ε+d,lt_add_of_pos_left _ he,ε+r,lt_add_of_pos_left _ he,
      success.mono l,Eventually.of_forall b⟩

theorem frequent_loss_psd (d r : ℝ) :
    (d:EReal) < compactRate X Y true r ↔
      ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ᶠ n : ℕ in atTop,
        blockLoss (range X) (range Y) d r n ≤ q^(2*n) :=
  occ_loss_psd kx ky hx hy true d r

theorem eventual_loss_psd (d r : ℝ) :
    (d:EReal) < compactRate X Y false r ↔
      ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ᶠ n : ℕ in atTop,
        blockLoss (range X) (range Y) d r n ≤ q^(2*n) :=
  occ_loss_psd kx ky hx hy false d r

end QuantumSpectral

#print axioms QuantumSpectral.occ_loss_psd
#print axioms QuantumSpectral.frequent_loss_psd
#print axioms QuantumSpectral.eventual_loss_psd
