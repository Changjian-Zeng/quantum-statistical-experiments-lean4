import FoldedAbsorption

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder

variable {I H K : Type} [Fintype I] [LinearOrder I] [Fintype H] [DecidableEq H]
  [Fintype K] [DecidableEq K]

open Filter

variable {d : ℕ} {X : I → Mat (Fin d)} (hx : ∀ i, IsQuantumState (X i)) {C : ℝ}

def deviationGap (C : ℝ) : Prop :=
  ∃ g : ℝ, 0 < g ∧ ∀ n : ℕ, ∃ F : WordFold d n, ∀ w : I → ℝ, prior w →
    (foldedDeviation F hx w (exp (-(C+g)*(n:ℝ))))^4 ≤
      (Fintype.card I : ℝ)^4 * (((n:ℝ)+1)^(d^2)) * exp (-g*(n:ℝ))

theorem pair_nonnegative (n : ℕ) {w : I → ℝ} (hw : prior w)
    (hx' : ∀ i, IsQuantumState (X i)) : 0 ≤ pairSum (copies X n) w := by
  have : Nonempty (Test Bool (Fin n → Fin d)) := test_exists
  refine Finset.sum_nonneg fun e _ => le_ciInf fun M => ?_
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (hw.1 i) (edge_nonneg (fun j => input_copies n j hx') e M i)

theorem decay_controls (h : deviationGap hx C) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n : ℕ in atTop, ∃ F : WordFold d n, ∃ t : ℝ, 0 < t ∧
      ∀ w : I → ℝ, prior w → foldedDeviation F hx w t < 1/4 ∧
        lossCoefficient (foldedDeviation F hx w t) * pairSum (copies X n) w +
          foldTail (Fintype.card I) d n t ≤
        exp (-r*(n:ℝ)) * pairSum (copies X n) w + exp (-(C+r)*(n:ℝ)) := by
  obtain ⟨g,hg,hf⟩ := h
  let m := Fintype.card I
  refine ⟨g/8,by positivity,?_⟩
  filter_upwards [decay_coefficient m d hg,
    absorb_power (((m:ℝ)-1) * (m:ℝ)) (d^2) (show C+g/8 < C+g by linarith)] with n h1 h2
  obtain ⟨F,hF⟩ := hf n
  refine ⟨F,exp (-(C+g)*(n:ℝ)),Real.exp_pos _,fun w hw => ?_⟩
  obtain ⟨hs,hb⟩ := h1 _ (Real.sqrt_nonneg _) (hF w hw)
  refine ⟨hs,add_le_add (mul_le_mul_of_nonneg_right hb (pair_nonnegative n hw hx)) ?_⟩
  simpa only [foldTail,m,mul_assoc] using h2

theorem folded_decay (hc : 2 ≤ Fintype.card I) (_hC : 0 < C) (h : deviationGap hx C) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n : ℕ in atTop, ∀ w : I → ℝ, prior w →
      |optimum (weighted w) (error (copies X n)) - pairSum (copies X n) w| ≤
        exp (-r*(n:ℝ)) * pairSum (copies X n) w + exp (-(C+r)*(n:ℝ)) := by
  obtain ⟨r,hr,hb⟩ := decay_controls hx h
  refine ⟨r,hr,?_⟩
  filter_upwards [hb] with n hn w hw
  obtain ⟨F,t,ht,hF⟩ := hn
  exact (folded_relative F hx w hw.1 hc ht (hF w hw).1).trans (hF w hw).2

theorem folded_uniform_decay (_hc : 2 ≤ Fintype.card I) (_hC : 0 < C) (h : deviationGap hx C)
    (hS : ∃ L : ℝ, 0 < L ∧ ∀ᶠ n : ℕ in atTop, ∀ w : I → ℝ, prior w →
      pairSum (copies X n) w ≤ L * exp (-C*(n:ℝ))) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n : ℕ in atTop,
      ∃ F : WordFold d n, uniformThreshold F hx (exp (-(C+r)*(n:ℝ))) := by
  obtain ⟨r,hr,hb⟩ := decay_controls hx h
  obtain ⟨L,_,hL⟩ := hS
  refine ⟨r/2,by positivity,?_⟩
  filter_upwards [hb,hL,absorb_power (L+1) 0 (show C+r/2 < C+r by linarith)]
    with n hn hu ha
  obtain ⟨F,t,ht,hF⟩ := hn
  refine ⟨F,fun w hw => ⟨t,ht,(hF w hw).1,(hF w hw).2.trans ?_⟩⟩
  refine (add_le_add (mul_le_mul_of_nonneg_left (hu w hw) (Real.exp_pos _).le) le_rfl).trans ?_
  rw [mul_left_comm,← Real.exp_add,show -r*(n:ℝ)+ -C*(n:ℝ) = -(C+r)*(n:ℝ) by ring]
  rw [pow_zero,mul_one,add_mul,one_mul] at ha
  exact ha

theorem decay_simulation (hc : 2 ≤ Fintype.card I) (hC : 0 < C) (h : deviationGap hx C)
    (hS : ∃ L : ℝ, 0 < L ∧ ∀ᶠ n : ℕ in atTop, ∀ w : I → ℝ, prior w →
      pairSum (copies X n) w ≤ L * exp (-C*(n:ℝ))) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n : ℕ in atTop,
      let ε := exp (-(C+r)*(n:ℝ))
      shift (error (copies X n)) (aggregate (copies X n)) ε ∧
      shift (aggregate (copies X n)) (error (copies X n)) ε ∧
      (∃ M : Test I (Fin n → Fin d), ∀ i,
        error (copies X n) M i ≤ pairPeak (copies X n) + ε) ∧
      ∀ (k : ℕ), 1 ≤ k → ∀ (B : Type) [Fintype B] [DecidableEq B]
        (Y : I → Mat B) (hy : ∀ i, IsQuantumState (Y i)),
        let p := pairPeak (copies X n)
        let s := sim (fun i => input_copies n i hx) hy k
        (∃ P, ∀ i, s P i ≤ p + ε) ∧
        (∀ P, p - optimum worst (error Y) - ε ≤ worst (s P)) ∧
        p - optimum worst (error Y) - ε ≤ optimum worst s ∧ optimum worst s ≤ p + ε := by
  obtain ⟨r,hr,ht⟩ := folded_uniform_decay hx hc hC h hS
  refine ⟨r,hr,?_⟩
  filter_upwards [ht] with n hn
  obtain ⟨F,hF⟩ := hn
  exact folded_simulation F hx hc hF

end MultipleDecisions
