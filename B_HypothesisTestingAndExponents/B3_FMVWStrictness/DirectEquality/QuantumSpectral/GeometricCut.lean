import QuantumSpectral.PolynomialLoss
import QuantumSpectral.StrictWindow
import QuantumSpectral.AbsorbPowers

/-! A geometric criterion for either time quantifier, without compactness
or cardinality assumptions on the two nonempty sets of labels. -/
namespace QuantumSpectral
open Matrix Set Filter
open scoped MatrixOrder ComplexOrder

variable {m : ℕ} {I J : Type} [Nonempty I] [Nonempty J]

private theorem recover_rows (X : I → Space m) (Y : J → Space m) {n : ℕ}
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

theorem geometric_cut (X : I → Space m) (Y : J → Space m)
    (hx : ∀ i, (X i).PosDef) (hy : ∀ j, (Y j).PosDef) (o : Bool) (d r : ℝ) :
    possible (repeated X) (repeated Y) o d r ↔
      ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ C : ℝ, 0 < C ∧ Occ o (fun n =>
        Decomposes (leftDomain (rootAt d '' range X)) (rightDomain (rootAt r '' range Y))
          n (C*q^n)) := by
  have hs : ∀ H ∈ range X, H.PosDef := by rintro _ ⟨i,rfl⟩; exact hx i
  have hr : ∀ G ∈ range Y, G.PosDef := by rintro _ ⟨j,rfl⟩; exact hy j
  constructor
  · intro h
    obtain ⟨ε,he,occ⟩ := scaled_rows X Y h
    have lt : Real.exp (-ε/2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    refine ⟨_,Real.exp_pos _,lt,Real.sqrt 2,by positivity,occ.mono ?_⟩
    intro n hn
    have e : scale (-ε) n = (Real.exp (-ε/2)^n)^2 := by
      rw [scale, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [← left_root _ hs, ← right_root _ hr] at hn
    have p := to_polynomial ((range_nonempty X).image _) ((range_nonempty Y).image _) hn
    rwa [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), e,
      Real.sqrt_sq (pow_nonneg (Real.exp_pos _).le _)] at p
  · rintro ⟨q,hq,lt,C,_,occ⟩
    have sq : q^2 < 1 := by nlinarith
    obtain ⟨ε,he,small⟩ := absorb_powers (pow_pos hq 2) sq (2*m^2) (4*C^2)
    let good (n : ℕ) := Decomposes (leftDomain (rootAt d '' range X))
      (rightDomain (rootAt r '' range Y)) n (C*q^n) ∧
      scale ε n * (4*C^2*((n:ℝ)+1)^(2*m^2)*(q^2)^n) ≤ 1
    have success : Occ o good := occ.and_eventually small
    have choose_test (n : ℕ) : ∃ T : Space (m^n), Eff T ∧
        (good n → ∀ i, scale (ε+d) n * (repeated X n i * (1-T)).trace.re ≤ 1) ∧
        (∀ j, scale (ε+r) n * (repeated Y n j * T).trace.re ≤ 1) := by
      by_cases hn : good n
      · have permit := from_polynomial hn.1
        have ps := positive_left (rootAt d '' range X) n
        have pr := positive_right (rootAt r '' range Y) n
        rw [left_root _ hs] at permit ps
        rw [right_root _ hr] at permit pr
        have e : 4 * overhead m n * (C*q^n)^2 = 4*C^2*((n:ℝ)+1)^(2*m^2)*(q^2)^n := by
          rw [overhead, mul_pow, pow_right_comm q n 2]
          ring
        rw [e] at permit
        obtain ⟨T,ht,l,b⟩ := recover_rows X Y ps pr permit hn.2
        exact ⟨T,ht,fun _ => l,b⟩
      · exact ⟨0,⟨PosSemidef.zero,by rw [sub_zero]; exact PosSemidef.one⟩,
          fun h => (hn h).elim,fun _ => by simp⟩
    choose T ht l b using choose_test
    exact ⟨T,ht,ε+d,lt_add_of_pos_left _ he,ε+r,lt_add_of_pos_left _ he,
      success.mono l,Eventually.of_forall b⟩

end QuantumSpectral
