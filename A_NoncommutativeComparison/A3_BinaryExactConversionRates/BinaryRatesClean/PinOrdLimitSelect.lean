import PinOrdLimitTypes

noncomputable section
namespace PinOrd
open Matrix QuantumCommon QCert MeasureTheory Topology Filter Set
open scoped Matrix.Norms.Frobenius ComplexConjugate
set_option maxHeartbeats 1800000

variable {I G : Type} [Fintype I] [DecidableEq I] [Group G]
    {R : G → Sq I} {f : I → ℂ}

theorem left_preserve (h : ∀ g h, R (g*h) = R g * R h)
    (g : G) {A : Sq I} (a : A ∈ Submodule.span ℂ (Set.range R)) :
    R g * A ∈ Submodule.span ℂ (Set.range R) := by
  induction a using Submodule.span_induction with
  | mem B b =>
    obtain ⟨k,rfl⟩ := b
    rw [← h]
    exact Submodule.subset_span (Set.mem_range_self _)
  | zero => rw [Matrix.mul_zero]; exact Submodule.zero_mem _
  | add B C _ _ x y => rw [Matrix.mul_add]; exact Submodule.add_mem _ x y
  | smul c B _ x => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c x

theorem diagonal_product (e : R 1 = 1) (h : ∀ g h, R (g*h) = R g * R h)
    (g : G) (d : R g = Matrix.diagonal f) (S : Finset ℂ) :
    Matrix.diagonal (fun i => ∏ b ∈ S, (f i - b)) ∈ Submodule.span ℂ (Set.range R) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,Matrix.diagonal_one]
    rw [← e]
    exact Submodule.subset_span (Set.mem_range_self _)
  | @insert a S ha ih =>
    have k := Submodule.sub_mem _ (left_preserve h g ih) (Submodule.smul_mem _ a ih)
    rw [d,diagonal_mul_diagonal,← Matrix.diagonal_smul,diagonal_sub] at k
    simpa only [Pi.smul_apply,smul_eq_mul,Finset.prod_insert ha,sub_mul] using k

theorem diagonal_fiber (e : R 1 = 1) (h : ∀ g h, R (g*h) = R g * R h)
    (g : G) (d : R g = Matrix.diagonal f) (z : ℂ) [DecidableEq ℂ] :
    Matrix.diagonal (fun i => if f i = z then (1:ℂ) else 0) ∈ Submodule.span ℂ (Set.range R) := by
  let S := (Finset.univ.image f).erase z
  have k : (∏ b ∈ S, (z - b)) ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun b hb => sub_ne_zero.mpr (Finset.mem_erase.mp hb).1.symm)
  have t := Submodule.smul_mem _ (∏ b ∈ S, (z - b))⁻¹ (diagonal_product e h g d S)
  rw [← Matrix.diagonal_smul] at t
  refine (show Matrix.diagonal (fun i => if f i = z then (1:ℂ) else 0) =
    Matrix.diagonal ((∏ b ∈ S, (z - b))⁻¹ • fun i => ∏ b ∈ S, (f i-b)) from ?_) ▸ ?_
  · congr 1
    funext i
    rw [Pi.smul_apply,smul_eq_mul]
    by_cases u : f i = z
    · simp only [u,if_true,inv_mul_cancel₀ k]
    · have j : f i ∈ S := Finset.mem_erase.mpr ⟨u,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      rw [if_neg u,Finset.prod_eq_zero j (show f i - f i = 0 from sub_self _),mul_zero]
  · exact t

theorem diagonal_select (e : R 1 = 1) (h : ∀ g h, R (g*h) = R g * R h)
    (g : G) (d : R g = Matrix.diagonal f)
    (P : I → Prop) [DecidablePred P] (c : ∀ i j, f i = f j → P i → P j) :
    Matrix.diagonal (fun i => if P i then (1:ℂ) else 0) ∈ Submodule.span ℂ (Set.range R) := by
  classical
  let S := (Finset.univ.filter P).image f
  have hs (i : I) : f i ∈ S ↔ P i := by
    constructor
    · intro u
      obtain ⟨j,hj,t⟩ := Finset.mem_image.mp u
      exact c j i t (Finset.mem_filter.mp hj).2
    · exact fun u => Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i,u⟩)
  have E : Matrix.diagonal (fun i => if P i then (1:ℂ) else 0) =
      ∑ z ∈ S, Matrix.diagonal (fun i => if f i = z then (1:ℂ) else 0) := by
    ext i j : 1
    rw [Matrix.sum_apply]
    by_cases a : i = j
    · subst j
      simp only [diagonal_apply_eq,Finset.sum_ite_eq,hs]
    · simp [diagonal_apply_ne _ a]
  rw [E]
  exact Submodule.sum_mem _ fun z _ => diagonal_fiber e h g d z

end PinOrd
#print axioms PinOrd.left_preserve
#print axioms PinOrd.diagonal_product
#print axioms PinOrd.diagonal_fiber
#print axioms PinOrd.diagonal_select
