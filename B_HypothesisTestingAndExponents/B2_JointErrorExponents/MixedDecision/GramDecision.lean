import GramBound

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder

variable {I H A : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
  [Fintype A] [DecidableEq A]

variable {g : A → I} (R : ColumnTest g)

theorem first_sum {w : A → ℝ} (hw : ∀ a, 0 < w a) :
    (∑ p : A × A, √(gramTerm (∑ i, R.op i) w p.1 p.2) *
      √(entryTerm R w p.1 p.2 + entryTerm R w p.2 p.1)) ≤
      2 * √(gramSum (∑ i, R.op i) w * columnError R w) := by
  have hp (a b) : 0 ≤ entryTerm R w a b := by
    unfold entryTerm
    split
    · exact le_rfl
    exact mul_nonneg (hw b).le (sq_nonneg _)
  let G := ∑ i, R.op i
  let f := fun p : A × A => gramTerm G w p.1 p.2
  let k := fun p : A × A => entryTerm R w p.1 p.2 + entryTerm R w p.2 p.1
  have he : ∑ p, k p ≤ 2 * columnError R w := by
    have h : (∑ b, ∑ a, entryTerm R w a b) ≤ columnError R w :=
      Finset.sum_le_sum fun b _ => entry_total R hw b
    simp only [k,Fintype.sum_prod_type,Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun a b => entryTerm R w a b),two_mul]
    exact add_le_add h h
  refine (Real.sum_sqrt_mul_sqrt_le (f := f) (g := k) Finset.univ
    (fun _ => gram_term_nonneg hw _ _ _) (fun _ => add_nonneg (hp _ _) (hp _ _))).trans ?_
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) (Real.sqrt_nonneg _)).trans ?_
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => gram_term_nonneg hw _ _ _)]
  have h : (∑ p, f p) * (2 * columnError R w) =
      2^2 * (gramSum G w * columnError R w) := by unfold gramSum f; ring
  rw [h,Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]

theorem second_sum {w : A → ℝ} (hw : ∀ a, 0 < w a) :
    (∑ p : A × A, cross (∑ i, R.op i) p.1 p.2 *
      √((w p.1*miss R p.1)*(w p.2*miss R p.2))) ≤
      deviation (∑ i, R.op i) * columnError R w := by
  let f := fun p : A × A => cross (∑ i, R.op i) p.1 p.2
  let k := fun p : A × A => (w p.1*miss R p.1)*(w p.2*miss R p.2)
  have hp (a) : 0 ≤ w a * miss R a := mul_nonneg (hw a).le (miss_nonneg R a)
  have hk (p) : 0 ≤ k p := mul_nonneg (hp _) (hp _)
  have he : (∑ p, (√(k p))^2) = columnError R w ^ 2 := by
    simp only [Real.sq_sqrt (hk _),Fintype.sum_prod_type,k,columnError,sq,Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
  refine (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ f (fun p => √(k p))).trans ?_
  rw [he,Real.sqrt_sq (error_nonneg_col R hw)]
  exact le_rfl

theorem grouped_estimate {w : A → ℝ} (hw : ∀ a, 0 < w a) :
    gramSum (∑ i, R.op i) w ≤ √(gramSum (∑ i, R.op i) w * columnError R w) +
      deviation (∑ i, R.op i) * columnError R w / 2 := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun (p : A × A) _ =>
    column_term R hw p.1 p.2
  rw [Finset.sum_add_distrib] at h
  have hs := h.trans (add_le_add (first_sum R hw) (second_sum R hw))
  unfold gramSum at hs ⊢
  linarith

def columnLoss (M : Test I H) (V : Matrix H A ℂ) (g : A → I) (w : A → ℝ) :=
  ∑ a, w a * (1 - ((Vᴴ * M.op (g a) * V) a a).re)

theorem povm_gram_lower (M : Test I H) (V : Matrix H A ℂ)
    (hg : grouped (Vᴴ * V) g) {w : A → ℝ} (hw : ∀ a, 0 < w a) :
    let T := gramSum (Vᴴ * V) w
    let E := columnLoss M V g w
    let δ := deviation (Vᴴ * V)
    T ≤ √(T*E) + δ*E/2 ∧ T ≤ √(T*E) + δ*E ∧
      (1-δ)*T ≤ E ∧ (1-2*δ)*T ≤ E := by
  let F := fun i => Vᴴ * M.op i * V
  have hs : ∑ i, F i = Vᴴ * V := by
    simp only [F,← Matrix.sum_mul,← Matrix.mul_sum,M.total,Matrix.mul_one]
  let S : ColumnTest g := ⟨F,fun i => (M.pos i).conjTranspose_mul_mul_same V,hs.symm ▸ hg⟩
  have he : columnError S w = columnLoss M V g w := rfl
  have ht : ∑ i, S.op i = Vᴴ * V := hs
  have h := grouped_estimate S hw
  rw [ht,he] at h
  have hE := error_nonneg_col S hw
  rw [he] at hE
  have hT : 0 ≤ gramSum (Vᴴ * V) w :=
    div_nonneg (Finset.sum_nonneg fun _ _ => gram_term_nonneg hw _ _ _) (by norm_num)
  have hd : 0 ≤ deviation (Vᴴ * V) := Real.sqrt_nonneg _
  have h' := gram_lower hT hE (show 0 ≤ deviation (Vᴴ * V) / 2 by positivity) (by linarith)
  dsimp only
  refine ⟨h,by linarith [mul_nonneg hd hE],by linarith,by linarith [mul_nonneg hd hT]⟩

theorem gram_infimum [Nonempty I] (V : Matrix H A ℂ)
    (hg : grouped (Vᴴ * V) g) {w : A → ℝ} (hw : ∀ a, 0 < w a) :
    (1-deviation (Vᴴ * V)) * gramSum (Vᴴ * V) w ≤
      ⨅ M : Test I H, columnLoss M V g w := by
  have : Nonempty (Test I H) := test_exists
  exact le_ciInf fun M => (povm_gram_lower M V hg hw).2.2.1

section Ordered
variable {B : Type} [Fintype B] [LinearOrder B]

omit [Fintype I] [DecidableEq I] in
theorem gram_unordered {f : B → I} {G : Mat B}
    (hp : G.IsHermitian) (hg : grouped G f) (w : B → ℝ) :
    gramSum G w = ∑ a, ∑ b, if a < b then harmonic (w a) (w b) * ‖G a b‖^2 else 0 := by
  let k := fun a b => if a < b then harmonic (w a) (w b) * ‖G a b‖^2 else 0
  have he (a b) : gramTerm G w a b = k a b + k b a := by
    rcases lt_trichotomy a b with h|h|h
    · simp [gramTerm,cross,k,h,not_lt.mpr h.le,h.ne]
    · subst b
      simp [gramTerm,cross,k,hg a a rfl]
    have hm : harmonic (w b) (w a) = harmonic (w a) (w b) := by
      unfold harmonic
      rw [mul_comm,add_comm]
    have hn : ‖G b a‖ = ‖G a b‖ := by rw [← hp.apply b a,norm_star]
    simp [gramTerm,cross,k,h,not_lt.mpr h.le,h.ne',hm,hn]
  simp only [gramSum,Fintype.sum_prod_type,he,Finset.sum_add_distrib]
  change ((∑ a, ∑ b, k a b) + ∑ a, ∑ b, k b a) / 2 = ∑ a, ∑ b, k a b
  rw [Finset.sum_comm (f := fun a b => k b a)]
  ring

end Ordered
end MultipleDecisions
