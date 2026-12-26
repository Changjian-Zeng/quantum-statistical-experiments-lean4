import AngleTrial

noncomputable section
namespace AngleExtension
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles FlagMixture FlagPowers Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1750000

open Set

theorem strict_sum {E ι : Type} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [Fintype ι] {A : Set E} (p : IsCompact A) (q : Convex ℝ A) (L : ι → E →L[ℝ] ℝ)
    (h : ∀ x ∈ A, ¬ ∀ i, 0 ≤ L i x) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ x ∈ A, (∑ i, w i * L i x) < 0 := by
  classical
  let D := ContinuousLinearMap.pi L
  have dis : Disjoint (D '' A) (Ici 0) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ b
    exact h x hx b
  obtain ⟨f,u,v,a,b,c⟩ := geometric_hahn_banach_compact_closed
    (q.linear_image D.toLinearMap) (p.image D.continuous) (convex_Ici _) isClosed_Ici dis
  have neg := c 0 self_mem_Ici
  rw [map_zero] at neg
  let e : ι → ι → ℝ := fun i j => if i = j then 1 else 0
  have ep (i : ι) : 0 ≤ f (e i) := by
    by_contra! n
    have g : 0 ≤ e i := by intro j; change 0 ≤ if i = j then (1 : ℝ) else 0; split <;> norm_num
    have t := c ((v / f (e i)) • e i) (Set.mem_Ici.mpr (smul_nonneg (div_nonneg_of_nonpos neg.le n.le) g))
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ n.ne] at t
    exact t.false
  refine ⟨fun i => f (e i),ep,fun x hx => ?_⟩
  have eq : ∑ i, L i x • e i = D x := by
    funext j
    simp [Finset.sum_apply,e,D]
  have t := ((a _ ⟨x,hx,rfl⟩).trans b).trans neg
  change f (D x) < 0 at t
  rw [← eq,map_sum] at t
  simpa only [map_smul,smul_eq_mul,mul_comm] using t

end AngleExtension
