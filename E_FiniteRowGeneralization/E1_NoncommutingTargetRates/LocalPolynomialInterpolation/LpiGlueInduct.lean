import LpiGlueSpan
import LpiGlueGain

namespace LocalPolynomialInterpolation
open Finset MvPolynomial SymmetricCondition

variable {σ T ι : Type}
local notation "Poly" => MvPolynomial σ ℂ

theorem glue_induct (I : T → Ideal Poly) (step : ∀ s j, GlueStep I s j) (s : Finset T) :
    ∃ K : ℕ, 1 ≤ K ∧ ∃ C : ℝ, 1 ≤ C ∧
      ∀ (n l : ℕ) (p : T → Poly) (M : ℝ), 0 ≤ M →
        (∀ i ∈ s, (p i).IsHomogeneous n) → (∀ i ∈ s, Mass (Scale 1) (p i) ≤ M) →
        (∀ i ∈ s, ∀ j ∈ s, p i - p j ∈ (I i ⊔ I j)^(K*l)) →
        ∃ q : Poly, q.IsHomogeneous n ∧ Mass (Scale 1) q ≤ C^(n+l+1)*M ∧
          ∀ i ∈ s, q - p i ∈ (I i)^l := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1,le_rfl,1,le_rfl,fun n l p M hm _ _ _ => ⟨0,isHomogeneous_zero _ _ _,?_,by simp⟩⟩
    simpa using hm
  | @insert j s hj ih =>
    obtain ⟨k,hk,C,hC,hq⟩ := ih
    obtain ⟨c,hc,A,hA,hr⟩ := step s j
    let B := C^c
    have hB : 1 ≤ B := one_le_pow₀ hC
    refine ⟨k*c,Nat.mul_pos hk hc,3*A*B,one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hA) hB,?_⟩
    intro n l p M hm hp hb hd
    have hj' := mem_insert_self j s
    have hs : ∀ i ∈ s, i ∈ insert j s := fun i hi => mem_insert_of_mem hi
    obtain ⟨q,he,hg,hi⟩ := hq n (c*l) p M hm (fun i h => hp i (hs i h))
      (fun i h => hb i (hs i h)) (fun i h t ht => by
        rw [← Nat.mul_assoc]
        exact hd i (hs i h) t (hs t ht))
    have h₁ : l ≤ c*l := Nat.le_mul_of_pos_left l hc
    have h₂ : c*l ≤ k*c*l := by
      rw [Nat.mul_assoc]
      exact Nat.le_mul_of_pos_left _ hk
    have hres (i : T) (h : i ∈ s) : p j-q ∈ (I i ⊔ I j)^(c*l) := by
      have u := Ideal.pow_le_pow_right h₂ (hd i (hs i h) j hj')
      have v := glue_pow_mono (show I i ≤ I i ⊔ I j from le_sup_left) (c*l) (hi i h)
      rw [show p j-q = -((p i-p j)+(q-p i)) by abel]
      exact Submodule.neg_mem _ (Ideal.add_mem _ u v)
    obtain ⟨r,hf,hg',hr₁,hr₂⟩ := hr n l _ ((hp j hj').sub he) hres
    refine ⟨q+r,he.add hf,?_,?_⟩
    · have hnn := scale_nn (σ := σ) (by norm_num : 0 ≤ (1:ℝ))
      have hu : Mass (Scale 1) q ≤ B^(n+l+1)*M := by
        apply hg.trans
        unfold B
        rw [← pow_mul]
        apply mul_le_mul_of_nonneg_right _ hm
        apply pow_le_pow_right₀ hC
        rw [mul_add,mul_add,mul_one]
        have t := Nat.le_mul_of_pos_left n hc
        omega
      apply (mass_add hnn _ _).trans
      apply le_trans _ (glue_gain hA hB hm (by omega : 1 ≤ n+l+1) hu)
      apply add_le_add le_rfl
      apply hg'.trans
      exact mul_le_mul_of_nonneg_left ((mass_sub hnn _ _).trans
        (add_le_add (hb j hj') le_rfl)) (by positivity)
    intro i h
    rcases mem_insert.mp h with rfl|hi'
    · rw [show q+r-p i = -(p i-q-r) by abel]
      exact Submodule.neg_mem _ hr₂
    rw [show q+r-p i = (q-p i)+r by abel]
    exact Ideal.add_mem _ (Ideal.pow_le_pow_right h₁ (hi i hi')) (hr₁ i hi')

end LocalPolynomialInterpolation
