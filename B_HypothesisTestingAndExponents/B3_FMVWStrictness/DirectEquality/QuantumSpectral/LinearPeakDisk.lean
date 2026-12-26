import QuantumSpectral.MetricGapQubit

/-! A polynomial disk has its center in the hull of its boundary.
The latitude lift uses one nonzero column with entries a and bz. -/
noncomputable section
namespace QuantumSpectral
open Matrix Set
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

private theorem disk_pull {F : ℂ → Space m}
    (hF : ∀ i j, ∃ p : Polynomial ℂ, ∀ z, F z i j = p.eval z)
    {q : Space m → ℂ} (hq : Poly q) :
    ∃ p : Polynomial ℂ, ∀ z, q (F z) = p.eval z := by
  induction hq with
  | const c => exact ⟨Polynomial.C c,by simp⟩
  | entry i j => exact hF i j
  | add _ _ l r =>
    obtain ⟨a,ha⟩ := l
    obtain ⟨b,hb⟩ := r
    exact ⟨a+b,fun z => by simp only [ha,hb,Polynomial.eval_add]⟩
  | mul _ _ l r =>
    obtain ⟨a,ha⟩ := l
    obtain ⟨b,hb⟩ := r
    exact ⟨a*b,fun z => by simp only [ha,hb,Polynomial.eval_mul]⟩

theorem polynomial_disk {F : ℂ → Space m} {E : Set (Space m)}
    (hF : ∀ i j, ∃ p : Polynomial ℂ, ∀ z, F z i j = p.eval z)
    (hb : ∀ z : Circle, F z ∈ E) : F 0 ∈ hull E := by
  intro q hq b h
  obtain ⟨p,hp⟩ := disk_pull hF hq
  rw [hp,← Polynomial.coeff_zero_eq_eval_zero]
  apply circle_coefficient p.coeff (Nat.zero_le p.natDegree)
  intro c hc
  let z : Circle := ⟨c,by
    change c ∈ Metric.sphere (0 : ℂ) 1
    rwa [Metric.mem_sphere,dist_zero_right]⟩
  have k := h _ (hb z)
  change ‖q (F c)‖ ≤ b at k
  rw [hp,Polynomial.eval_eq_sum_range] at k
  simpa only [mul_comm] using k

theorem latitude_hull (a b : ℝ) :
    a • phaseState 0 ∈ hull (gramSet (Set.range (latitude a b))) := by
  let F (z : ℂ) : Space 2 := !![(a : ℂ), 0; (b : ℂ)*z, 0]
  have center : F 0 = a • phaseState 0 := by
    ext i j
    rw [Matrix.smul_apply,Complex.real_smul]
    fin_cases i <;> fin_cases j <;> simp [F,phaseState,vecMulVec_apply]
  rw [← center]
  apply polynomial_disk
  · intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨Polynomial.C (a:ℂ),by simp [F]⟩
    · exact ⟨0,by simp [F]⟩
    · exact ⟨Polynomial.C (b:ℂ) * Polynomial.X,by simp [F]⟩
    · exact ⟨0,by simp [F]⟩
  · intro z
    refine ⟨_,mem_range_self z,le_of_eq ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F,Matrix.mul_apply,Fin.sum_univ_two,
      latitude,vecMulVec_apply]

end QuantumSpectral

#print axioms QuantumSpectral.polynomial_disk
#print axioms QuantumSpectral.latitude_hull
