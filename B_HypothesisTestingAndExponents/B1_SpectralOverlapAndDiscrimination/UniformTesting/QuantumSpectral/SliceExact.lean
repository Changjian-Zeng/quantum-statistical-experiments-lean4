import QuantumSpectral.SliceJoin
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! A summable sequence of decomposition costs gives exact interpolation
on the two original trace slices. No values on other hull points are prescribed. -/
noncomputable section
namespace QuantumSpectral
open Filter Finset Matrix
open scoped Topology
variable {m : ℕ}

def ExactSlice (A B : Set (Space m)) (t : ℝ) : Prop :=
  ∃ f : Space m → ℂ, Approximable (A ∪ B) f ∧
    (∀ Z ∈ A, Z.trace = (t:ℂ) → f Z = 0) ∧
    ∀ Z ∈ B, Z.trace = (t:ℂ) → f Z = 1

private theorem delta_bound {z : ℂ} {u : ℕ → ℂ} {a : ℕ → ℝ} {L : ℝ}
    (hp : ‖z‖ ≤ L) (j : ℕ) (h : ∀ i, ‖u i‖ ≤ a i) :
    ‖u (j+1) - z*u j‖ ≤ a (j+1) + L*a j := by
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  exact add_le_add (h (j+1)) (mul_le_mul hp (h j) (norm_nonneg _) ((norm_nonneg _).trans hp))

private theorem delta_complement {z : ℂ} {u : ℕ → ℂ} {a : ℕ → ℝ} {L : ℝ}
    (hp : ‖z‖ ≤ L) (j : ℕ) (h : ∀ i, ‖z^i - u i‖ ≤ a i) :
    ‖u (j+1) - z*u j‖ ≤ a (j+1) + L*a j := by
  have e : u (j+1) - z*u j = - ((z^(j+1) - u (j+1)) - z*(z^j - u j)) := by
    rw [pow_succ]
    ring
  rw [e,norm_neg]
  exact delta_bound (u := fun i => z^i - u i) hp j h

/-- Adjacent-degree differences are polynomial, summable on both domains with
the same majorant, and telescope exactly on the fixed slice. -/
theorem exactSlice_of_summable {A B : Set (Space m)} {t M : ℝ} {b : ℕ → ℝ}
    (ht : 0 < t) (_hm : 0 ≤ M) (top : ∀ Z ∈ A ∪ B, ‖Z.trace‖ ≤ M)
    (_hb : ∀ n, 0 ≤ b n) (dec : ∀ n, Decomposes A B n (b n))
    (sum : Summable (fun n => b n/t^n)) : ExactSlice A B t := by
  unfold Decomposes at dec
  choose f hf using dec
  let p (Z : Space m) := Z.trace/(t:ℂ)
  let a (j : ℕ) := b j/t^j
  let u (j : ℕ) (Z : Space m) := f j Z/(t:ℂ)^j
  let w (j : ℕ) (Z : Space m) := u (j+1) Z - p Z*u j Z
  have left (Z) (hz : Z ∈ A) (j : ℕ) : ‖u j Z‖ ≤ a j := by
    unfold u a
    rw [norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht.le]
    exact div_le_div_of_nonneg_right ((hf j).2.1 Z hz) (by positivity)
  have right (Z) (hz : Z ∈ B) (j : ℕ) : ‖p Z^j - u j Z‖ ≤ a j := by
    unfold p u a
    rw [div_pow,← sub_div,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht.le]
    exact div_le_div_of_nonneg_right ((hf j).2.2 Z hz) (by positivity)
  have bound (j : ℕ) (Z) (hz : Z ∈ A ∪ B) : ‖w j Z‖ ≤ a (j+1) + (M/t)*a j := by
    have hp : ‖p Z‖ ≤ M/t := by
      unfold p
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg ht.le]
      exact div_le_div_of_nonneg_right (top Z hz) ht.le
    rcases hz with l|r
    · exact delta_bound (u := fun n => u n Z) hp j (left Z l)
    · exact delta_complement (u := fun n => u n Z) hp j (right Z r)
  have sm : Summable (fun j => a (j+1) + (M/t)*a j) :=
    ((summable_nat_add_iff 1).mpr sum).add (sum.mul_left (M/t))
  have conv := tendstoUniformlyOn_tsum_nat (f := w) sm bound
  let F (Z : Space m) := u 0 Z + ∑' j, w j Z
  have final (Z : Space m) (hz : Z ∈ A ∪ B) (eq : Z.trace = (t:ℂ)) :
      Tendsto (fun n => u n Z) atTop (𝓝 (F Z)) := by
    have e : p Z = 1 := by
      unfold p
      rw [eq,div_self (by exact_mod_cast ht.ne')]
    have tel (n : ℕ) : u 0 Z + ∑ j ∈ range n, w j Z = u n Z := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ, ← add_assoc,ih]
        simp [w,e]
    have h := (tendsto_const_nhds (x := u 0 Z)).add (conv.tendsto_at hz)
    simpa only [tel] using h
  refine ⟨F,?_,?_,?_⟩
  · have tr : Poly (fun Z : Space m => Z.trace) :=
      poly_sum Finset.univ (fun Z i => Z i i) (fun i => Poly.entry i i)
    have pp : Poly p := by
      unfold p
      simp only [div_eq_mul_inv]
      exact tr.mul (.const _)
    have pu (j) : Poly (u j) := by
      unfold u
      simp only [div_eq_mul_inv]
      exact (hf j).1.poly.mul (.const _)
    have pw (j) : Poly (w j) := (pu (j+1)).sub (pp.mul (pu j))
    intro ε he
    obtain ⟨n,hn⟩ := (Metric.tendstoUniformlyOn_iff.mp conv ε he).exists
    refine ⟨fun Z => u 0 Z + ∑ j ∈ range n, w j Z,
      (pu 0).add (poly_sum (range n) (fun Z j => w j Z) pw),fun Z hz => ?_⟩
    have h := hn Z hz
    rw [dist_comm,dist_eq_norm] at h
    simpa only [F,add_sub_add_left_eq_sub] using h.le
  · intro Z hz eq
    apply tendsto_nhds_unique (final Z (.inl hz) eq)
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun j => by
      simpa only [dist_zero_right] using left Z hz j) sum.tendsto_atTop_zero
  · intro Z hz eq
    apply tendsto_nhds_unique (final Z (.inr hz) eq)
    rw [tendsto_iff_dist_tendsto_zero]
    have e : p Z = 1 := by
      unfold p
      rw [eq,div_self (by exact_mod_cast ht.ne')]
    exact squeeze_zero (fun _ => dist_nonneg) (fun j => by
      rw [dist_comm,dist_eq_norm]
      simpa only [e,one_pow] using right Z hz j) sum.tendsto_atTop_zero

end QuantumSpectral

#print axioms QuantumSpectral.ExactSlice
#print axioms QuantumSpectral.exactSlice_of_summable
