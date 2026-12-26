import QuantumCommon.OrderDomain
import Diag

/-! Exact simultaneous compression onto the support of the sum.
The new space is indexed by the positive eigenvalues, with multiplicity.
Its dimension need not be known in advance. -/
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder
set_option maxHeartbeats 1800000
variable {I : Type} [Fintype I] [DecidableEq I]

theorem frame_support_single {R : Sq I} (hr : R.PosSemidef) (hne : R ≠ 0) :
    ∃ (J : Type) (_f : Fintype J) (_d : DecidableEq J) (_n : Nonempty J) (V : Matrix I J ℂ),
      Vᴴ * V = 1 ∧ V * Vᴴ * R = R ∧ (Vᴴ * R * V).PosDef := by
  let U : Sq I := hr.1.eigenvectorUnitary
  let d := hr.1.eigenvalues
  have hd : ∀ i, 0 ≤ d i := hr.eigenvalues_nonneg
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self hr.1.eigenvectorUnitary
  have hR : R = U * realDiag d * Uᴴ := spec_eq hr.1
  let J := {i : I // 0 < d i}
  have hJ : Nonempty J := by
    by_contra h
    have hz (i : I) : d i = 0 := le_antisymm (le_of_not_gt (fun hi => h ⟨⟨i,hi⟩⟩)) (hd i)
    apply hne
    rw [hR]
    simp [realDiag,hz]
  let L : Matrix I J ℂ := Matrix.of fun i j => if i = j.val then 1 else 0
  have hL : Lᴴ * L = 1 := by
    ext i j
    rw [Matrix.mul_apply,Finset.sum_eq_single i.val]
    · simp [L,Matrix.one_apply,Subtype.val_inj]
    · intro k _ hk
      simp [L,hk]
    · simp
  have hfix : L * Lᴴ * realDiag d = realDiag d := by
    ext i j
    rw [realDiag,Matrix.mul_diagonal]
    rcases (hd j).eq_or_lt with h|h
    · by_cases e : i = j
      · subst i
        simp [← h]
      · simp [← h,e]
    · let k : J := ⟨j,h⟩
      rw [Matrix.mul_apply,Finset.sum_eq_single k]
      · by_cases e : i = j
        · subst i
          simp [L,k]
        · simp [L,k,e]
      · intro l _ hl
        have he : j ≠ l.val := fun e => hl (Subtype.ext e.symm)
        simp [L,he]
      · simp
  let f : J → ℝ := fun i => d i.val
  have hD : realDiag d * L = L * realDiag f := by
    ext i j
    rw [realDiag,realDiag,Matrix.diagonal_mul,Matrix.mul_diagonal]
    by_cases e : i = j.val
    · subst i
      simp [L,f]
    · simp [L,e]
  refine ⟨J,inferInstance,inferInstance,hJ,U*L,?_,?_,?_⟩
  · rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ U,hu,Matrix.one_mul,hL]
  · rw [hR,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U,hu,Matrix.one_mul,← Matrix.mul_assoc L Lᴴ,
      ← Matrix.mul_assoc (L*Lᴴ),hfix]
  · rw [hR,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U,hu,Matrix.one_mul,← Matrix.mul_assoc Uᴴ U,hu,Matrix.one_mul,hD,
      ← Matrix.mul_assoc,hL,Matrix.one_mul]
    exact realDiag_pos (d := f) (fun i => i.property)

theorem frame_support {τ : Type} [Fintype τ] {A : τ → Sq I} (ha : ∀ i, (A i).PosSemidef)
    (hne : (∑ i, A i) ≠ 0) :
    ∃ (J : Type) (_f : Fintype J) (_d : DecidableEq J) (_n : Nonempty J) (V : Matrix I J ℂ),
      Vᴴ * V = 1 ∧ (∀ i, V * Vᴴ * A i = A i) ∧ (∑ i, Vᴴ * A i * V).PosDef := by
  classical
  have hR : (∑ i, A i).PosSemidef := posSemidef_sum _ fun i _ => ha i
  obtain ⟨J,f,d,n,V,hV,he,hp⟩ := frame_support_single hR hne
  refine ⟨J,f,d,n,V,hV,?_,?_⟩
  · intro i
    apply domain_fix (ha i) hR _ he
    apply domain_of_le
    have h := posSemidef_sum (Finset.univ.erase i) (x := A) (fun j _ => ha j)
    rwa [Finset.sum_erase_eq_sub (Finset.mem_univ i)] at h
  · simpa only [Matrix.mul_sum,Matrix.sum_mul] using hp

end QuantumCommon
