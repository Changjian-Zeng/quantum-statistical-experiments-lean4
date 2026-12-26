import PowerOverlap
import TraceSeparation
import FoldedPowers

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory ZeroInterDuality Real
open scoped ComplexOrder MatrixOrder

variable {I : Type} [Fintype I] [LinearOrder I] {d n : ℕ}
  {P Q : Mat (Fin d)} {X : I → Mat (Fin d)} {C g : ℝ}

theorem pos_power_agree (hp : P.PosDef) (s : ℝ) :
    matPosRpow P s = spectralPow hp.isHermitian s := by
  rw [matPosRpow,dite_eq_left hp.isHermitian]
  simp only [ite_eq_left (hp.eigenvalues_pos _)]
  rfl

def HasSquare (F : WordFold d n) :=
  ∀ P Q : Mat (Fin d), P.PosDef → Q.PosDef → ∀ s : ℝ, 0 < s → s < 1 →
    squarePower (F.forward.apply (tensorPowerMat P n)) (F.forward.apply (tensorPowerMat Q n)) s =
      (squarePower P Q s)^n

def GapAt (X : I → Mat (Fin d)) (C g : ℝ) :=
  ∀ i j, ¬ Commute (X i) (X j) →
    ∃ s ∈ Set.Ioo (0:ℝ) 1, 0 < squarePower (X i) (X j) s ∧
      squarePower (X i) (X j) s ≤ exp (-(C+2*g))

omit [LinearOrder I] in
theorem actual_gap (hf : ∀ i, BlockDiagMemory.IsFaithfulState (X i)) (hb : pairBound hf C) :
    ∃ g > 0, GapAt X C g := by
  obtain ⟨r,hr,h⟩ := sep_uniform hf hb
  refine ⟨r/2,by positivity,fun i j nc => ?_⟩
  obtain ⟨s,hs,eq⟩ := h i j nc
  refine ⟨s,hs,?_⟩
  rw [squarePower,pos_power_agree (hf i).1,pos_power_agree (hf j).1,
    show 2*(r/2)=r by ring]
  exact eq

theorem decay_quotient {x t D : ℝ} (h : exp (-(C+g)*t) * x ≤ D * exp (-(C+2*g)*t)) :
    x ≤ D * exp (-g*t) := by
  apply le_of_mul_le_mul_left _ (exp_pos (-(C+g)*t))
  rwa [← mul_assoc,mul_comm _ D,mul_assoc,← exp_add,show -(C+g)*t + -g*t = -(C+2*g)*t by ring]

omit [LinearOrder I] in
theorem prior_at_most_one {w : I → ℝ} (hw : prior w) (i : I) : w i ≤ 1 :=
  (Finset.single_le_sum (f := w) (fun a _ => hw.1 a) (Finset.mem_univ i)).trans_eq hw.2

theorem pair_exponential (hf : ∀ i, BlockDiagMemory.IsFaithfulState (X i)) (hgap : GapAt X C g)
    {F : WordFold d n} (hF : HasSquare F) {w : I → ℝ} (hw : prior w)
    {i j : I} (nc : ¬ Commute (X i) (X j)) :
    let T := retainedProjector (folded_states F (fun i => (hf i).isQuantumState))
      w (exp (-(C+g)*(n:ℝ)))
    (T i * T j).trace.re ^ 2 ≤ (F.size:ℝ) * exp (-g*(n:ℝ)) := by
  obtain ⟨s,hs,p,l⟩ := hgap i j nc
  let t := exp (-(C+g)*(n:ℝ))
  have u := retained_pair_bound (folded_states F (fun i => (hf i).isQuantumState)) w
    (exp_pos (-(C+g)*(n:ℝ))) zero_lt_one (one_mul t).le hs.1 hs.2 i j
    (prior_at_most_one hw i) (prior_at_most_one hw j)
  unfold foldedRows copies at u
  rw [hF _ _ (hf i).1 (hf j).1 s hs.1 hs.2] at u
  refine decay_quotient (u.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  rw [mul_comm (-(C+2*g)),exp_nat_mul]
  exact pow_le_pow_left₀ p.le l n

theorem sum_fourth {J : Type} [Fintype J] {x : ℝ} (f : J → ℝ)
    (h : ∀ j, f j ^ 2 ≤ x) :
    (∑ j, f j) ^ 2 ≤ (Fintype.card J : ℝ)^2 * x := by
  have e := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : J => (1:ℝ)) f
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at e
  have m := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at m
  rw [sq (Fintype.card J : ℝ),mul_assoc]
  exact e.trans (mul_le_mul_of_nonneg_left m (Nat.cast_nonneg _))

theorem deviation_exponential (hf : ∀ i, BlockDiagMemory.IsFaithfulState (X i)) (hgap : GapAt X C g)
    (hn : ∀ i j, i ≠ j → ¬ Commute (X i) (X j))
    {F : WordFold d n} (hF : HasSquare F) {w : I → ℝ} (hw : prior w) :
    (foldedDeviation F (fun i => (hf i).isQuantumState) w (exp (-(C+g)*(n:ℝ))))^4 ≤
      (Fintype.card I:ℝ)^4 * (((n:ℝ)+1)^(d^2)) * exp (-g*(n:ℝ)) := by
  let T := retainedProjector (folded_states F (fun i => (hf i).isQuantumState))
    w (exp (-(C+g)*(n:ℝ)))
  let a := fun ij : I × I =>
    if ij.1 = ij.2 then (0:ℝ) else (T ij.1 * T ij.2).trace.re
  have bd (ij : I × I) : (a ij)^2 ≤ (F.size:ℝ) * exp (-g*(n:ℝ)) := by
    unfold a
    split
    · rw [zero_pow (by decide : 2 ≠ 0)]
      positivity
    next h => exact pair_exponential hf hgap hF hw (hn _ _ h)
  have lim := sum_fourth a bd
  rw [Fintype.card_prod,Nat.cast_mul,← sq,← pow_mul,Fintype.sum_prod_type] at lim
  rw [show 4 = 2*2 by rfl,pow_mul,foldedDeviation,spectral_overlap]
  refine lim.trans ?_
  have k : (F.size:ℝ) ≤ ((n:ℝ)+1)^(d^2) := by exact_mod_cast F.bound
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right k (exp_pos _).le) (by positivity)

end MultipleDecisions
