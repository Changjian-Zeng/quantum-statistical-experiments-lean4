import QuantumCommon.AngleData

/-! Postprocessing an erasure experiment, with an arbitrary number of rows.
Only the shared symbol must be decoded without knowing the row. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

theorem angle_word_shared (s : ℝ) (n : ℕ) (i : Fin 2) :
    law (angleLaw s i) n 0 = s ^ n := by
  fin_cases i <;> simp [law, angleLaw]

theorem angle_word_private (s : ℝ) (n : ℕ) (w : Fin n → Fin 3) (hw : w ≠ 0) :
    law (angleLaw s 0) n w = 0 ∨ law (angleLaw s 1) n w = 0 := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hw
  change w k ≠ 0 at hk
  have hor : w k = 1 ∨ w k = 2 := by omega
  rcases hor with he|he
  · right
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [angleLaw, he])
  · left
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [angleLaw, he])

theorem angle_letter_sum (s : ℝ) (i : Fin 2) : ∑ j, angleLaw s i j = 1 := by
  fin_cases i <;> simp [angleLaw, Fin.sum_univ_succ]

theorem angle_letter_nonneg {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (i : Fin 2) :
    ∀ j, 0 ≤ angleLaw s i j := by
  intro j
  fin_cases i <;> fin_cases j <;> simp [angleLaw, hs, hs']

variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
private theorem split_distribution (p q : κ → ℝ) (a : ℝ)
    (hp : ∀ j, 0 ≤ p j) (sp : ∑ j, p j = 1) (sq : ∑ j, q j = 1)
    (h : ∀ j, a * p j ≤ q j) :
    ∃ w : κ → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
      ∀ j, a * p j + w j * (1 - a) = q j := by
  have hz (j) : 0 ≤ q j - a * p j := sub_nonneg.mpr (h j)
  have hs : ∑ j, (q j - a * p j) = 1 - a := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sp, sq, mul_one]
  have hn : 0 ≤ 1 - a := hs ▸ Finset.sum_nonneg fun j _ => hz j
  rcases hn.eq_or_lt with he|ht
  · have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ Finset.univ) => hz j)).mp (hs.trans he.symm)
    refine ⟨p,hp,sp,fun j => ?_⟩
    rw [← he, mul_zero, add_zero]
    exact (sub_eq_zero.mp (hall j (Finset.mem_univ _))).symm
  · refine ⟨fun j => (q j - a * p j) / (1 - a),fun j => div_nonneg (hz j) ht.le,?_,fun j => ?_⟩
    · rw [← Finset.sum_div, hs, div_self ht.ne']
    · rw [div_mul_cancel₀ _ ht.ne', add_sub_cancel]

/-- Input symbols outside c identify their row. The same distribution p is
prepared at c and each output law must accommodate its own share of p.
The formula also covers rows supported entirely on c. -/
theorem erasure_prepare (x : τ → ι → ℝ) (y : τ → κ → ℝ) (c : ι) (f : ι → τ)
    (sx : ∀ i, ∑ k, x i k = 1) (sy : ∀ i, ∑ j, y i j = 1)
    (hf : ∀ i k, k ≠ c → x i k ≠ 0 → f k = i)
    (p : κ → ℝ) (hp : ∀ j, 0 ≤ p j) (sp : ∑ j, p j = 1)
    (h : ∀ i j, x i c * p j ≤ y i j) :
    Exact (fun i => diagLaw (x i)) (fun i => diagLaw (y i)) := by
  choose w hw sw he using fun i => split_distribution p (y i) (x i c) hp sp (sy i) (h i)
  let K := fun j k => if k = c then p j else w (f k) j
  have hn : ∀ j k, 0 ≤ K j k := by
    intro j k
    dsimp [K]
    split
    · exact hp j
    · exact hw _ _
  have hs : ∀ k, ∑ j, K j k = 1 := by
    intro k
    by_cases hk : k = c <;> simp [K, hk, sp, sw]
  have row (i j) : ∑ k, K j k * x i k = y i j := by
    calc
      _ = ∑ k, (w i j * x i k + if k = c then (p j - w i j) * x i c else 0) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k = c
        · simp [hk, K]; ring
        · by_cases hx : x i k = 0
          · simp [hk, hx]
          · simp [K, hk, hf i k hk hx]
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, sx, Finset.sum_ite_eq', ← he i j]
        simp only [Finset.mem_univ, ite_true]
        ring
  obtain ⟨Φ,hΦ⟩ := QuantumErasure.stochastic_channel K hn hs
  refine ⟨Φ,fun i => ?_⟩
  simp only [diagLaw, hΦ, row]

/-- For arbitrary diagonal outputs this single common probability vector
is also necessary, even if the channel can act coherently on the input. -/
theorem erasure_exact_iff (x : τ → ι → ℝ) (y : τ → κ → ℝ) (c : ι) (f : ι → τ)
    (hx : ∀ i k, 0 ≤ x i k) (sx : ∀ i, ∑ k, x i k = 1) (sy : ∀ i, ∑ j, y i j = 1)
    (hf : ∀ i k, k ≠ c → x i k ≠ 0 → f k = i) :
    Exact (fun i => diagLaw (x i)) (fun i => diagLaw (y i)) ↔
      ∃ p : κ → ℝ, (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧ ∀ i j, x i c * p j ≤ y i j := by
  constructor
  · rintro ⟨Φ, he⟩
    let d := fun k : ι => if k = c then (1 : ℝ) else 0
    have hd := diagonal_state d (fun k => by dsimp [d]; split <;> simp) (by simp [d])
    refine ⟨fun j => (Φ.apply (diagLaw d) j j).re, fun j =>
      (Complex.nonneg_iff.mp (Φ.apply_posSemidef hd.1).diag_nonneg).1, ?_, ?_⟩
    · have hu := congrArg Complex.re ((Φ.apply_trace (diagLaw d)).trans hd.2)
      simpa only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Complex.one_re] using hu
    · intro i j
      have pos : (diagLaw (x i) - (x i c : ℂ) • diagLaw d).PosSemidef := by
        rw [diagLaw,diagLaw,← diagonal_smul,diagonal_sub,posSemidef_diagonal_iff]
        intro k
        rw [Pi.smul_apply, smul_eq_mul, sub_nonneg]
        have hk : x i c * d k ≤ x i k := by
          by_cases h : k = c
          · simp [d, h]
          · simpa [d, h] using hx i k
        exact_mod_cast hk
      have ht := Φ.apply_posSemidef pos
      rw [Φ.apply_sub,Φ.apply_smul,he i] at ht
      have hj := (Complex.nonneg_iff.mp (ht.diag_nonneg (i := j))).1
      simpa [Matrix.sub_apply,diagLaw,Matrix.smul_apply,sub_nonneg] using hj
  · rintro ⟨p,hp,sp,h⟩
    exact erasure_prepare x y c f sx sy hf p hp sp h

/-- Two erasure laws allow an exact tensor conversion precisely under
the shared-word threshold. Includes zero copies and deterministic rows. -/
theorem angle_post_iff {s t : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (n m : ℕ) :
    Exact (angleWords s n) (angleWords t m) ↔ s^n ≤ t^m := by
  let x := fun i => law (angleLaw s i) n
  let y := fun i => law (angleLaw t i) m
  let f := fun w => if x 0 w = 0 then (1 : Fin 2) else 0
  let p := fun w : Fin m → Fin 3 => if w = 0 then (1 : ℝ) else 0
  have hf : ∀ i k, k ≠ 0 → x i k ≠ 0 → f k = i := by
    intro i k hk hx
    fin_cases i
    · change x 0 k ≠ 0 at hx
      simp [f, hx]
    · change x 1 k ≠ 0 at hx
      have hz : x 0 k = 0 := (angle_word_private s n k hk).resolve_right hx
      simp [f, hz]
  have e (a : ℝ) (k : ℕ) : angleWords a k = fun i => diagLaw (law (angleLaw a i) k) :=
    funext fun i => law_diag _ _
  rw [e s n, e t m]
  have ce := erasure_exact_iff x y 0 f (fun i => law_nonneg _ n (angle_letter_nonneg hs hs' i))
    (fun i => law_sum _ n (angle_letter_sum s i))
    (fun i => law_sum _ m (angle_letter_sum t i)) hf
  apply ce.trans
  constructor
  · rintro ⟨q,_,sq,h⟩
    calc
      s^n = ∑ j, s^n * q j := by rw [← Finset.mul_sum,sq,mul_one]
      _ ≤ ∑ j : Fin m → Fin 3, if j = 0 then t^m else 0 := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hu (i : Fin 2) : s^n * q j ≤ law (angleLaw t i) m j := by
          simpa only [x, y, angle_word_shared] using h i j
        by_cases hj : j = 0
        · simpa [hj,angle_word_shared] using hu 0
        · rw [ite_eq_right hj]
          rcases angle_word_private t m j hj with h0|h1
          · exact (hu 0).trans h0.le
          · exact (hu 1).trans h1.le
      _ = _ := by simp
  · intro h
    refine ⟨p,(fun j => by dsimp [p]; split <;> simp),by simp [p],?_⟩
    intro i j
    by_cases hj : j = 0
    · simpa [hj,x,y,p,angle_word_shared] using h
    · simp only [p, ite_eq_right hj, mul_zero]
      exact law_nonneg _ m (angle_letter_nonneg ht ht' i) j

theorem angle_post_general {s t : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (n m : ℕ) (h : s^n ≤ t^m) :
    Exact (angleWords s n) (angleWords t m) :=
  (angle_post_iff hs hs' ht ht' n m).mpr h

theorem angle_post (n m : ℕ) (h : (22/25:ℝ)^n ≤ (2/5:ℝ)^m) :
    Exact (angleWords (22/25) n) (angleWords (2/5) m) :=
  angle_post_general (by norm_num) (by norm_num) (by norm_num) (by norm_num) n m h

end QuantumCommon
