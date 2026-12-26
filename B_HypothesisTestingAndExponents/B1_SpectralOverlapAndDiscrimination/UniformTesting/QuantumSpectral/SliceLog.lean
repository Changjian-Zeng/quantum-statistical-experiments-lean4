import QuantumSpectral.SliceSandwich

/-! Polynomial loss comparison and logarithmic deviations, uniform in an arbitrary index. -/
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder

private theorem log_step {x c b : ℝ} {n : ℕ} (hx : 0 < x) (hc : 0 < c)
    (hb : 0 < b) (hn : 0 < n) :
    (c^(2*n) ≤ b*x ∧ x ≤ b*c^(2*n)) ↔
      |Real.log x / n - 2 * Real.log c| ≤ Real.log b / n := by
  have hr : 0 < (n:ℝ) := by exact_mod_cast hn
  have diff : Real.log x / n - 2 * Real.log c =
      (Real.log x - Real.log (c^(2*n))) / n := by
    rw [Real.log_pow,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
  rw [diff,abs_div,abs_of_pos hr,div_le_div_iff_of_pos_right hr,abs_le,
    ← Real.log_le_log_iff (by positivity : 0 < c^(2*n)) (mul_pos hb hx),
    ← Real.log_le_log_iff hx (by positivity : 0 < b*c^(2*n)),
    Real.log_mul hb.ne' hx.ne',Real.log_mul hb.ne' (pow_pos hc (2*n)).ne']
  constructor <;> rintro ⟨l,u⟩ <;> constructor <;> linarith

/-- One pair of polynomial constants for all indices and block lengths is equivalent
to one logarithmic deviation constant for all indices and block lengths. -/
theorem uniform_sandwich_iff_log {ι : Type*} (c : ι → ℝ) (L : ι → ℕ → ℝ)
    (hc : ∀ i, 0 < c i) (hl : ∀ i n, 0 < n → 0 < L i n) :
    (∃ B : ℝ, 0 < B ∧ ∃ k : ℕ, ∀ i, ∀ n : ℕ, 0 < n →
        c i^(2*n) ≤ B*((n:ℝ)+1)^k*L i n ∧ L i n ≤ B*((n:ℝ)+1)^k*c i^(2*n)) ↔
      ∃ K : ℝ, 0 < K ∧ ∀ i, ∀ n : ℕ, 0 < n →
        |Real.log (L i n) / n - 2 * Real.log (c i)| ≤ K * Real.log ((n:ℝ)+1) / n := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have step (n : ℕ) (hn : 0 < n) : Real.log 2 ≤ Real.log ((n:ℝ)+1) := by
    have h : (1:ℝ) ≤ n := by exact_mod_cast hn
    exact Real.log_le_log (by norm_num) (by linarith)
  constructor
  · rintro ⟨B,hB,k,h⟩
    refine ⟨|Real.log B| / Real.log 2 + k + 1,by positivity,fun i n hn => ?_⟩
    refine ((log_step (hl i n hn) (hc i) (by positivity : 0 < B*((n:ℝ)+1)^k) hn).mp
      (h i n hn)).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    rw [Real.log_mul hB.ne' (by positivity),Real.log_pow]
    have b := mul_le_mul_of_nonneg_left (step n hn)
      (by positivity : 0 ≤ |Real.log B| / Real.log 2)
    rw [div_mul_cancel₀ _ h2.ne'] at b
    linarith only [b,le_abs_self (Real.log B),h2.trans_le (step n hn)]
  · rintro ⟨K,hK,h⟩
    obtain ⟨k,hk⟩ := exists_nat_gt K
    refine ⟨1,one_pos,k,fun i n hn => ?_⟩
    apply (log_step (hl i n hn) (hc i) (by positivity) hn).mpr
    refine (h i n hn).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    rw [one_mul,Real.log_pow]
    exact mul_le_mul_of_nonneg_right hk.le (h2.le.trans (step n hn))

variable {m : ℕ} {S R : Set (Space m)}
  (ks : IsCompact S) (kr : IsCompact R) (ns : S.Nonempty) (nr : R.Nonempty)
  (hs : ∀ X ∈ S, X.PosDef) (hr : ∀ Y ∈ R, Y.PosDef) (d r : ℝ)
include ks kr ns nr hs hr

theorem blockLoss_pos_of_radius (hc : 0 < pathRadius S R d r)
    (n : ℕ) (hn : 0 < n) : 0 < blockLoss S R d r n := by
  obtain ⟨K,hK,k,h⟩ := path_polynomial_lower ks kr ns nr hs hr d r
  exact pos_of_mul_pos_right ((pow_pos hc (2*n)).trans_le (h n hn)) (by positivity)

theorem lossBound_iff_log (hc : 0 < pathRadius S R d r) :
    LossBound S R d r (pathRadius S R d r) ↔
      ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 0 < n →
        |Real.log (blockLoss S R d r n) / n - 2 * Real.log (pathRadius S R d r)| ≤
          K * Real.log ((n:ℝ)+1) / n := by
  rw [lossBound_iff_sandwich ks kr ns nr hs hr d r]
  simpa only [forall_const] using
    uniform_sandwich_iff_log (fun _ : Unit => pathRadius S R d r)
      (fun _ => blockLoss S R d r) (fun _ => hc)
      (fun _ => blockLoss_pos_of_radius ks kr ns nr hs hr d r hc)

end QuantumSpectral

#print axioms QuantumSpectral.uniform_sandwich_iff_log
#print axioms QuantumSpectral.blockLoss_pos_of_radius
#print axioms QuantumSpectral.lossBound_iff_log

