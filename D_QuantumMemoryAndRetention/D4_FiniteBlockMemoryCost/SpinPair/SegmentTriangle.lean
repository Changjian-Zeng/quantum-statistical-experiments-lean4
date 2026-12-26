import SegmentMean

noncomputable section
namespace SegmentProjection
open Finset

variable {m p : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def offset (z : Fin p × Fin p) : ℤ := (z.2.val:ℤ) - z.1.val

def offsetEquiv (p : ℕ) (d : ℤ) :
    Fin (p-d.natAbs) ≃ {z : Fin p × Fin p // offset z = d} where
  toFun i := ⟨(⟨i.val+(-d).toNat,by omega⟩,⟨i.val+d.toNat,by omega⟩), by
    simp only [offset]
    omega⟩
  invFun z := ⟨z.val.1.val-(-d).toNat, by
    have h := z.property
    unfold offset at h
    omega⟩
  left_inv i := by
    apply Fin.ext
    dsimp
    omega
  right_inv z := by
    have h := z.property
    unfold offset at h
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega

theorem offset_count (p : ℕ) (d : ℤ) :
    (univ.filter (fun z : Fin p × Fin p => offset z = d)).card = p - d.natAbs := by
  rw [← Fintype.card_subtype,← Fintype.card_congr (offsetEquiv p d),Fintype.card_fin]

def kernel (p : ℕ) (i x : ℤ) : ℂ := ((p-(x-i).natAbs:ℕ):ℂ) / (p:ℂ)^2

theorem kernel_sum (p : ℕ) (i : ℤ) (e : ℤ → E) :
    ∑ x ∈ Ioo (i-p) (i+p), kernel p i x • e x =
      ((p:ℂ)^2)⁻¹ • ∑ z : Fin p × Fin p, e (i+z.2.val-z.1.val) := by
  have w (x : ℤ) : kernel p i x • e x =
      ((p:ℂ)^2)⁻¹ • ∑ z : Fin p × Fin p, if offset z = x-i then e x else 0 := by
    rw [← sum_filter,sum_const,offset_count,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,kernel]
    rw [div_eq_inv_mul]
  simp_rw [w]
  rw [← smul_sum,sum_comm]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  have h (x : ℤ) : offset z = x-i ↔ i+z.2.val-z.1.val = x := by unfold offset; omega
  simp_rw [h]
  rw [sum_ite_eq,ite_eq_left]
  rw [mem_Ioo]
  omega

theorem triangle_mean [NeZero p] (e : ℤ → E) (i : Fin m) :
    mean p e i = ∑ x ∈ Ioo ((i.val:ℤ)-p) ((i.val:ℤ)+p), kernel p i x • e x := by
  rw [mean_sum,kernel_sum]

end SegmentProjection
