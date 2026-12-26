import QuantumCommon.ArcRootWordTransfer

/-! Isolate a nonzero spectral slice by polynomial operations.
The predicate can describe a matrix algebra with constrained blocks. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder
set_option maxHeartbeats 1800000
variable {K : Type} [Fintype K] [DecidableEq K]

theorem arcRoot_spectral_slice {C : Sq K} (hc : C.IsHermitian)
    (S : Sq K → Prop) (h₁ : S 1) (hs : ∀ P (c : ℂ), S P → S (C*P - c • P)) (w : K) :
    ∃ P : Sq K, S P ∧ P ≠ 0 ∧ C * P = (hc.eigenvalues w : ℂ) • P := by
  let U := (hc.eigenvectorUnitary : Sq K)
  let d := hc.eigenvalues
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self hc.eigenvectorUnitary
  have hv : U * Uᴴ = 1 := Unitary.coe_mul_star_self hc.eigenvectorUnitary
  have hd : Uᴴ * C = realDiag d * Uᴴ := by
    have he : C = U * realDiag d * Uᴴ := spec_eq hc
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
          Matrix.sub_apply,realDiag,diagonal_mul,Matrix.smul_apply,smul_eq_mul,sub_mul]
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
    rw [realDiag,diagonal_mul,Matrix.smul_apply,smul_eq_mul]
    by_cases h : d i = d w
    · rw [h]
    rw [hz i (Finset.mem_univ _) h j,mul_zero,mul_zero]
  rw [← Matrix.one_mul (C*P),← hv,Matrix.mul_assoc,e,← Matrix.mul_assoc,hv,Matrix.one_mul]

end QuantumCommon
