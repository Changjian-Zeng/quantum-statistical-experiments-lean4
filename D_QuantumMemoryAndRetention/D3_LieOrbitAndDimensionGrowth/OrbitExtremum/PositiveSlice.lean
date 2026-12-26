import DualForm

noncomputable section
namespace JointTransport
open Matrix
open scoped ComplexOrder

set_option maxHeartbeats 1800000
variable {K : Type} [Fintype K] [DecidableEq K]

theorem spectral_slice {C : Sq K} (hc : C.IsHermitian)
    (S : Sq K → Prop) (h₁ : S 1) (hs : ∀ P (c : ℂ), S P → S (C*P - c • P)) (w : K) :
    ∃ P : Sq K, S P ∧ P ≠ 0 ∧ C * P = (hc.eigenvalues w : ℂ) • P := by
  let U := (hc.eigenvectorUnitary : Sq K)
  let d := hc.eigenvalues
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self hc.eigenvectorUnitary
  have hv : U * Uᴴ = 1 := Unitary.coe_mul_star_self hc.eigenvectorUnitary
  have hd : Uᴴ * C = diagonal (fun i => (d i : ℂ)) * Uᴴ := by
    have he : C = U * diagonal (fun i => (d i : ℂ)) * Uᴴ := hc.spectral_theorem
    rw [he,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul]
  obtain ⟨b,hb⟩ : ∃ b, Uᴴ w b ≠ 0 := by
    by_contra! he
    have e := congrArg (fun A : Sq K => A w w) hu
    simp only [Matrix.mul_apply,he,zero_mul,Finset.sum_const_zero,Matrix.one_apply_eq,
      zero_ne_one] at e
  have hi (s : Finset K) : ∃ P : Sq K, S P ∧ (Uᴴ*P) w b ≠ 0 ∧
      ∀ j ∈ s, d j ≠ d w → ∀ k, (Uᴴ*P) j k = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,h₁,by rwa [Matrix.mul_one],by simp⟩
    | @insert j s _ ih =>
      obtain ⟨P,hp,hn,hz⟩ := ih
      by_cases h : d j = d w
      · refine ⟨P,hp,hn,?_⟩
        intro i hi e
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact (e h).elim
        exact hz i hi e
      have e (i k : K) :
          (Uᴴ * (C*P - (d j:ℂ) • P)) i k = ((d i:ℂ)-d j) * (Uᴴ*P) i k := by
        rw [Matrix.mul_sub,Matrix.mul_smul,← Matrix.mul_assoc,hd,Matrix.mul_assoc,
          Matrix.sub_apply,diagonal_mul,Matrix.smul_apply,smul_eq_mul,sub_mul]
      refine ⟨_,hs _ (d j) hp,?_,?_⟩
      · rw [e]
        exact mul_ne_zero (sub_ne_zero.mpr (fun e => h (Complex.ofReal_injective e.symm))) hn
      intro i hi g k
      rw [e]
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [sub_self,zero_mul]
      rw [hz i hi g,mul_zero]
  obtain ⟨P,hp,hn,hz⟩ := hi Finset.univ
  refine ⟨P,hp,fun e => hn (by rw [e,Matrix.mul_zero]; rfl),?_⟩
  have e : Uᴴ * (C * P) = Uᴴ * ((d w:ℂ) • P) := by
    rw [← Matrix.mul_assoc,hd,Matrix.mul_assoc,Matrix.mul_smul]
    ext i j
    rw [diagonal_mul,Matrix.smul_apply,smul_eq_mul]
    by_cases h : d i = d w
    · rw [h]
    rw [hz i (Finset.mem_univ _) h j,mul_zero,mul_zero]
  rw [← Matrix.one_mul (C*P),← hv,Matrix.mul_assoc,e,← Matrix.mul_assoc,hv,Matrix.one_mul]



variable {I J E : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Ring E] [StarRing E] [Algebra ℂ E]

def choi (T : Sq I →ₗ[ℂ] Sq J) : Sq (I × J) :=
  Matrix.of fun x y => T (Matrix.single x.1 y.1 1) x.2 y.2

theorem eigen_column (g : E →⋆ₐ[ℂ] Sq J) (T : Sq I →ₗ[ℂ] Sq J)
    (hg : ∀ H, ∃ a, g a = T H) (hc : (choi T).IsHermitian)
    (w : I × J) : ∃ Z : I → E,
      (∃ i, g (Z i) ≠ 0) ∧ ∀ i, (∑ j, T (Matrix.single i j 1) * g (Z j)) =
        (hc.eigenvalues w : ℂ) • g (Z i) := by
  let b (P : Sq (I × J)) (i j : I) := P.submatrix (Prod.mk i) (Prod.mk j)
  have hb (P : Sq (I × J)) (i j : I) :
      b (choi T * P) i j = ∑ k, T (Matrix.single i k 1) * b P k j := by
    ext a c
    simp only [b, Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.sum_apply, choi, Matrix.of_apply]
  let S (P : Sq (I × J)) := ∀ i j, ∃ a, g a = b P i j
  have h₁ : S 1 := by
    intro i j
    by_cases h : i = j
    · subst j
      refine ⟨1, ?_⟩
      rw [map_one]
      ext a c
      simp [b, Matrix.one_apply]
    refine ⟨0, ?_⟩
    rw [map_zero]
    ext a c
    simp [b, h]
  have hs (P : Sq (I × J)) (c : ℂ) (hp : S P) : S (choi T * P - c • P) := by
    intro i j
    choose L hL using hg
    choose R hR using (fun k => hp k j)
    refine ⟨(∑ k, L (Matrix.single i k 1) * R k) - c • R i, ?_⟩
    change _ = b (choi T * P) i j - c • b P i j
    simp only [hb, map_sub, map_smul, map_sum, map_mul, hL, hR]
  obtain ⟨P, hp, hn, he⟩ := spectral_slice hc S h₁ hs w
  obtain ⟨i, j, hn'⟩ : ∃ i j, b P i j ≠ 0 := by
    by_contra! h
    apply hn
    ext ⟨i, a⟩ ⟨j, c⟩
    exact congrArg (fun M : Sq J => M a c) (h i j)
  choose Z hz using (fun k => hp k j)
  refine ⟨Z, ⟨i, by rw [hz]; exact hn'⟩, ?_⟩
  intro k
  simp only [hz]
  rw [← hb, he]
  rfl

end JointTransport