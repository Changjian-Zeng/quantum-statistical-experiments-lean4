import TraceSign

noncomputable section
namespace TraceHull
open Filter Topology
set_option maxHeartbeats 900000
variable {J : Type} [Fintype J] {S : Set (J → ℝ)} {d : J → ℝ}

def sums (S : Set (J → ℝ)) : Set (J → ℝ) :=
  {v | ∃ (I : Type) (_ : Fintype I) (A : I → J → ℝ) (c : I → ℝ),
    (∀ i, A i ∈ S) ∧ (∀ i, 0 ≤ c i) ∧ v = ∑ i, c i • A i}

omit [Fintype J] in
theorem sums_zero (S : Set (J → ℝ)) : 0 ∈ sums S := by
  refine ⟨Empty,inferInstance,Empty.elim,Empty.elim,fun i => isEmptyElim i,fun i => isEmptyElim i,?_⟩
  simp

omit [Fintype J] in
theorem sums_ray {x : J → ℝ} (hx : x ∈ S) {a : ℝ} (ha : 0 ≤ a) : a • x ∈ sums S := by
  exact ⟨Unit,inferInstance,fun _ => x,fun _ => a,fun _ => hx,fun _ => ha,by simp⟩

omit [Fintype J] in
theorem sums_convex (S : Set (J → ℝ)) : Convex ℝ (sums S) := by
  rintro _ ⟨I,iI,A,c,hA,hc,rfl⟩ _ ⟨K,iK,B,d,hB,hd,rfl⟩ a b ha hb _
  refine ⟨I ⊕ K,inferInstance,Sum.elim A B,Sum.elim (fun i => a*c i) (fun k => b*d k),
    ?_,?_,?_⟩
  · rintro (i|k)
    · exact hA i
    exact hB k
  · rintro (i|k)
    · exact mul_nonneg ha (hc i)
    exact mul_nonneg hb (hd k)
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.smul_sum,smul_smul]

theorem signs (f : (J → ℝ) →L[ℝ] ℝ) : ∃ c : J → ℝ, ∀ v, f v = ∑ i, c i * v i := by
  classical
  let e : J → J → ℝ := fun i => Pi.single i 1
  refine ⟨fun i => f (e i), fun v => ?_⟩
  have a : ∑ i, v i • e i = v := by
    funext j
    simp [e,Finset.sum_apply,Pi.single_apply,mul_ite]
  exact (congrArg f a).symm.trans (by simp only [map_sum,map_smul,smul_eq_mul,mul_comm])

theorem joint_closure (hs : ∀ v ∈ S, ∀ i, 0 ≤ v i) (hd : ∀ i, 0 ≤ d i)
    (p : BlockSign S d) : d ∈ closure (sums S) := by
  by_contra hn
  obtain ⟨f,t,lo,up⟩ := geometric_hahn_banach_point_closed
    (sums_convex S).closure isClosed_closure hn
  have ht : t < 0 := by simpa using up _ (subset_closure (sums_zero S))
  obtain ⟨c,hc⟩ := signs f
  have h : ∀ v ∈ S, 0 ≤ ∑ i, c i * v i := by
    intro v hv
    rw [← hc]
    by_contra! neg
    have k := up _ (subset_closure (sums_ray hv (div_nonneg_of_nonpos ht.le neg.le)))
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ neg.ne] at k
    exact lt_irrefl _ k
  rw [hc] at lo
  exact (lo.trans ht).not_ge (real_sign hs hd p h)

end TraceHull
