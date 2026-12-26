import OrderedScores

noncomputable section
namespace FlagOrder
open Set
set_option maxHeartbeats 1800000
variable {R E D : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup D] [Module ℝ D]

structure Weak (Q : Set D) : Prop where
  zero : 0 ∈ Q
  add : ∀ {x y}, x ∈ Q → y ∈ Q → x+y ∈ Q
  scale : ∀ {r : ℝ} {x}, 0 < r → x ∈ Q → r • x ∈ Q
  total : ∀ x, x ∈ Q ∨ -x ∈ Q

variable [FiniteDimensional ℝ E] {Q : Set D}

theorem direction (P : Weak Q) (s : Finset R) (v : R → E) (w : R → D)
    (hw : ∀ g : R → ℝ, (∀ i ∈ s, 0 ≤ g i) → ∑ i ∈ s, g i • v i = 0 →
      ∑ i ∈ s, g i • w i = 0) (big : Module.finrank ℝ E < s.card) :
    ∃ g : R → ℝ, ∑ i ∈ s, g i • v i = 0 ∧ (∑ i ∈ s, g i • w i) ∈ Q ∧
      ∃ i ∈ s, 0 < g i := by
  classical
  have dep : ¬LinearIndependent ℝ (fun i : s => v i) := fun h =>
    big.not_ge (by simpa using h.fintype_card_le_finrank)
  obtain ⟨f,eq,i,hi⟩ := Fintype.not_linearIndependent_iff.mp dep
  let b := fun j => if h : j ∈ s then f ⟨j,h⟩ else 0
  have hb : ∑ j ∈ s, b j • v j = 0 := by
    rw [← Finset.sum_attach]
    have z (x : s) : b x = f x := by simp [b]
    simp_rw [z]
    exact eq
  have neg : ∑ j ∈ s, -b j • v j = 0 := by simp [hb]
  have nz : b i ≠ 0 := by simpa [b] using hi
  obtain ⟨g,hg,pg,ng⟩ : ∃ g : R → ℝ, ∑ j ∈ s, g j • v j = 0 ∧
      (∑ j ∈ s, g j • w j) ∈ Q ∧ g i ≠ 0 := by
    rcases P.total (∑ j ∈ s, b j • w j) with h|h
    · exact ⟨b,hb,h,nz⟩
    exact ⟨fun j => -b j,neg,by simpa using h,neg_ne_zero.mpr nz⟩
  by_cases pr : ∃ j ∈ s, 0 < g j
  · exact ⟨g,hg,pg,pr⟩
  push Not at pr
  have e := hw (fun j => -g j) (fun j hj => neg_nonneg.mpr (pr j hj)) (by simp [hg])
  exact ⟨fun j => -g j,by simp [hg],e.symm ▸ P.zero,i,i.property,
    neg_pos.mpr ((pr i i.property).lt_of_ne ng)⟩

theorem sparsify [Fintype R] (P : Weak Q) (v : R → E) (w : R → D)
    (hw : ∀ s : Finset R, ∀ g : R → ℝ, (∀ i ∈ s, 0 ≤ g i) → ∑ i ∈ s, g i • v i = 0 →
      ∑ i ∈ s, g i • w i = 0) :
    ∃ s : Finset R, ∃ b : R → ℝ, (∀ i ∈ s, 0 ≤ b i) ∧
      ∑ i ∈ s, b i • v i = ∑ i, v i ∧
      (∑ i, w i) - ∑ i ∈ s, b i • w i ∈ Q ∧ s.card ≤ Module.finrank ℝ E := by
  classical
  let ok := fun s : Finset R => ∃ b : R → ℝ, (∀ i ∈ s, 0 ≤ b i) ∧
    ∑ i ∈ s, b i • v i = ∑ i, v i ∧ (∑ i, w i) - ∑ i ∈ s, b i • w i ∈ Q
  have init : ok Finset.univ := ⟨fun _ => 1,fun _ _ => zero_le_one,by simp,by simpa using P.zero⟩
  obtain ⟨s,hs,minimal⟩ := Finset.exists_min_image (Finset.univ.filter ok) Finset.card
    ⟨Finset.univ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,init⟩⟩
  obtain ⟨b,hb,hv,hq⟩ := (Finset.mem_filter.mp hs).2
  refine ⟨s,b,hb,hv,hq,?_⟩
  by_contra! big
  obtain ⟨g,hg,p,i,hi,pi⟩ := direction P s (fun j => b j • v j) (fun j => b j • w j)
    (fun f hf eq => by
      simp_rw [smul_smul] at eq ⊢
      exact hw s (fun j => f j*b j) (fun j hj => mul_nonneg (hf j hj) (hb j hj)) eq) big
  obtain ⟨k,hk,m⟩ := s.exists_max_image g ⟨i,hi⟩
  have u := pi.trans_le (m i hi)
  let a := fun j => (1-(g k)⁻¹*g j)*b j
  have eq {F : Type} [AddCommGroup F] [Module ℝ F] (f : R → F) :
      ∑ j ∈ s.erase k, a j • f j = (∑ j ∈ s, b j • f j) -
        (g k)⁻¹ • ∑ j ∈ s, g j • b j • f j := by
    have key := Finset.sum_erase_add _ (fun j => a j • f j) hk
    rw [show a k = 0 by simp [a,u.ne'],zero_smul,add_zero] at key
    rw [key]
    simp only [a,mul_smul,sub_smul,one_smul,Finset.sum_sub_distrib,Finset.smul_sum]
  have small : ok (s.erase k) := by
    refine ⟨a,fun j hj => ?_,by rw [eq,hg,smul_zero,sub_zero,hv],?_⟩
    · have t := Finset.mem_of_mem_erase hj
      exact mul_nonneg (sub_nonneg.mpr (by
        rw [← div_eq_inv_mul]
        exact (div_le_one u).mpr (m j t))) (hb j t)
    rw [eq,sub_sub_eq_add_sub,add_sub_right_comm]
    exact P.add hq (P.scale (inv_pos.mpr u) p)
  exact (Finset.card_erase_lt_of_mem hk).not_ge
    (minimal _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,small⟩))

end FlagOrder