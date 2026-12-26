import QuantumCommon.SingularPair
import QuantumCommon.MaskCompare
import QuantumCommon.MaskScale
import QuantumCommon.ScaleBlock

/-! At the largest scale for which L dominates a positive multiple of S,
a single shared coordinate removes the auxiliary factor from every
matrix order test. Neither input needs to be invertible. -/
namespace QuantumCommon
open Matrix QCert Real
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1200000
variable {J : Type} [Fintype J] [DecidableEq J] {V L S : Sq J}

private theorem order_uncong (hv : IsUnit V) (Z : Sq J) :
    V⁻¹ * (V * Z * Vᴴ) * (V⁻¹)ᴴ = Z := by
  have h := Matrix.nonsing_inv_mul _ (V.isUnit_iff_isUnit_det.mp hv)
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h,Matrix.one_mul,Matrix.mul_assoc,
    ← conjTranspose_mul,h,conjTranspose_one,Matrix.mul_one]

private theorem tensor_touch {I : Type} [Fintype I] {p q : J → ℝ}
    (hv : IsUnit V) (el : L = V * diagonal (fun j => (p j : ℂ)) * Vᴴ)
    (es : S = V * diagonal (fun j => (q j : ℂ)) * Vᴴ)
    (i : J) (hi : 0 < p i) (he : q i = p i) (B W : Sq I)
    (h : ((B ⊗ₖ L) - W ⊗ₖ S).PosSemidef) : (B-W).PosSemidef := by
  classical
  let X : Sq (I × J) := (1 : Sq I) ⊗ₖ V⁻¹
  have f (A : Sq I) (D : Sq J) :
      X * (A ⊗ₖ (V * D * Vᴴ)) * Xᴴ = A ⊗ₖ D := by
    unfold X
    rw [conjTranspose_kronecker,← mul_kronecker_mul,← mul_kronecker_mul,
      Matrix.one_mul,conjTranspose_one,Matrix.mul_one,order_uncong hv]
  have hu := h.mul_mul_conjTranspose_same X
  rw [Matrix.mul_sub,Matrix.sub_mul,el,es,f,f] at hu
  have hw := hu.submatrix (fun k : I => (k,i))
  have e : (B ⊗ₖ diagonal (fun j => (p j : ℂ)) - W ⊗ₖ diagonal (fun j => (q j : ℂ))).submatrix
      (fun k : I => (k,i)) (fun k : I => (k,i)) = (p i : ℂ) • (B-W) := by
    ext j k
    simp only [submatrix_apply,Matrix.sub_apply,kroneckerMap_apply,diagonal_apply_eq,he,
      Matrix.smul_apply,smul_eq_mul]
    ring
  rw [e] at hw
  have hd := hw.smul (show (0:ℂ) ≤ ((p i)⁻¹ : ℝ) by exact_mod_cast (inv_pos.mpr hi).le)
  rwa [smul_smul,← Complex.ofReal_mul,inv_mul_cancel₀ hi.ne',Complex.ofReal_one,one_smul] at hd

theorem scale_cancel (I : Type) [Fintype I] (hl : L.PosSemidef) (hs : S.PosSemidef)
    (hne : S ≠ 0) (h : ∃ t : ℝ, (tiltRow L t - S).PosSemidef) :
    ∃ a : ℝ, 0 < a ∧ (L - (a:ℂ) • S).PosSemidef ∧
      ∀ B W : Sq I, ((B ⊗ₖ L) - W ⊗ₖ ((a:ℂ) • S)).PosSemidef → (B-W).PosSemidef := by
  obtain ⟨V,p,q,hv,hp,hq,el,es⟩ := exists_psd_pair hl hs
  obtain ⟨t,ht⟩ := h
  have hu := ht.mul_mul_conjTranspose_same V⁻¹
  rw [tiltRow,Matrix.mul_sub,Matrix.sub_mul,scaled_diag el,es,
    order_uncong hv,order_uncong hv] at hu
  have hpq (j : J) (hj : 0 < q j) : 0 < p j := by
    have hz := (Complex.nonneg_iff.mp (hu.diag_nonneg (i := j))).1
    rw [Matrix.sub_apply,diagonal_apply_eq,diagonal_apply_eq,Complex.sub_re,
      Complex.ofReal_re,Complex.ofReal_re,sub_nonneg] at hz
    exact pos_of_mul_pos_right (hj.trans_le hz) (exp_pos t).le
  let T := Finset.univ.filter fun j => 0 < q j
  have hn : T.Nonempty := by
    by_contra h0
    have hz (j : J) : q j = 0 := by
      refine le_antisymm (le_of_not_gt fun hj => h0 ?_) (hq j)
      exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
    apply hne
    rw [es]
    simp [hz]
  obtain ⟨i,hi,hm⟩ := Finset.exists_min_image T (fun j => p j / q j) hn
  have hq' : 0 < q i := (Finset.mem_filter.mp hi).2
  let a := p i / q i
  have ha : 0 < a := div_pos (hpq i hq') hq'
  have eh := scaled_diag es (log a)
  rw [exp_log ha] at eh
  refine ⟨a,ha,?_,tensor_touch hv el eh i (hpq i hq') (div_mul_cancel₀ _ hq'.ne')⟩
  rw [el,eh]
  apply mask_difference
  intro j
  by_cases hj : 0 < q j
  · exact (le_div_iff₀ hj).mp (hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩))
  · rw [le_antisymm (le_of_not_gt hj) (hq j),mul_zero]
    exact hp j

end QuantumCommon
