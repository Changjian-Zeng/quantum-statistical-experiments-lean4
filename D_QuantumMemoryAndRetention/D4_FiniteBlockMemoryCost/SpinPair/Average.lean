import Groups
noncomputable section
namespace GroupSampling
open Finset Module
open scoped InnerProductSpace
variable {I J E D : Type} [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Fintype D] {k : ℕ} {r t : ℝ} {n : D → ℕ}

def stacked (w : D → ℝ) (A : ∀ d, Fin (n d) → I → E) (a : Σ d, Fin (n d)) (i : I) : E :=
  (√(w a.1) : ℂ) • A a.1 a.2 i

theorem stack_bound {w : D → ℝ} (hw : ∀ d, 0 ≤ w d) (tot : ∑ d, w d = 1)
    {A : ∀ d, Fin (n d) → I → E} (b : ∀ d, SideBound (A d) r) : SideBound (stacked w A) r := by
  intro x
  rw [Fintype.sum_sigma]
  have e (d) (j : Fin (n d)) :
      ‖∑ i, x i • stacked w A ⟨d,j⟩ i‖^2 = w d * ‖∑ i, x i • A d j i‖^2 := by
    simp only [stacked,smul_comm (x _) ((√(w d) : ℂ)),← smul_sum,norm_smul,
      Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,Real.sq_sqrt (hw d)]
  simp_rw [e,← mul_sum]
  calc
    _ ≤ ∑ d, w d * (r * ∑ i, ‖x i‖ ^ 2) :=
      sum_le_sum (fun d _ => mul_le_mul_of_nonneg_left (b d x) (hw d))
    _ = _ := by rw [← sum_mul,tot,one_mul]

omit [Fintype I] [Fintype J] in
theorem scaled_width [FiniteDimensional ℂ E] (c : ℂ) (A : I → E) (B : J → E) :
    imageWidth (fun i => c • A i) (fun j => c • B j) ≤ imageWidth A B := by
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ (⟨i,rfl⟩|⟨j,rfl⟩)
  · exact Submodule.smul_mem _ c (Submodule.subset_span (Or.inl ⟨i,rfl⟩))
  · exact Submodule.smul_mem _ c (Submodule.subset_span (Or.inr ⟨j,rfl⟩))

variable [FiniteDimensional ℂ E]

theorem average {w : D → ℝ} (hw : ∀ d, 0 ≤ w d) (tot : ∑ d, w d = 1)
    {X : D → I → J → ℂ} (f : ∀ d, Realizes E (X d) r t k) :
    Realizes E (fun i j => ∑ d, (w d : ℂ) * X d i j) r t k := by
  unfold Realizes at f
  choose n A B l u e b using f
  apply package (stacked w A) (stacked w B) (stack_bound hw tot l) (stack_bound hw tot u)
  · intro i j
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun d _ => ?_
    rw [← e d,mul_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [stacked,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
      ← mul_assoc,← sq,← Complex.ofReal_pow,Real.sq_sqrt (hw d)]
  · rintro ⟨d,a⟩
    exact (scaled_width (√(w d) : ℂ) (A d a) (B d a)).trans (b d a)

end GroupSampling
