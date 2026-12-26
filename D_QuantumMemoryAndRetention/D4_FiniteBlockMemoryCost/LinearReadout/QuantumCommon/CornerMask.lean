import QuantumCommon.WeightProfile

/-! Multiplication by a single frequency transports each frequency
component separately. In particular, invariant corners are preserved. -/
namespace QuantumCommon
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {d : ι → ℝ} {A B E : Matrix ι ι ℂ} {r : ℝ}

theorem corner_mask_shift (hd : ∀ i, 0 < d i) (A : Matrix ι ι ℂ) (t : ℝ) :
    diagonal (fun i => (d i : ℂ)) * weightMask d A t =
      (t : ℂ) • (weightMask d A t * diagonal (fun i => (d i : ℂ))) := by
  ext i j
  rw [diagonal_mul,Matrix.smul_apply,mul_diagonal,smul_eq_mul,weightMask,of_apply]
  split
  · rename_i h
    rw [(div_eq_iff (hd j).ne').mp h, Complex.ofReal_mul]
    ring
  · simp

private theorem corner_entry (hd : ∀ i, 0 < d i)
    (hb : diagonal (fun i => (d i : ℂ)) * B =
      (r : ℂ) • (B * diagonal (fun i => (d i : ℂ))))
    (i j : ι) (hij : B i j ≠ 0) : d i / d j = r := by
  have he := congrArg (fun M : Matrix ι ι ℂ => M i j) hb
  change (diagonal (fun i => (d i : ℂ)) * B) i j =
    ((r : ℂ) • (B * diagonal (fun i => (d i : ℂ)))) i j at he
  rw [diagonal_mul,Matrix.smul_apply,smul_eq_mul,mul_diagonal] at he
  apply (div_eq_iff (hd j).ne').mpr
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul]
  apply mul_right_cancel₀ hij
  rw [he,mul_assoc,mul_comm (B i j)]

private theorem corner_product (hd : ∀ i, 0 < d i) (hr : 0 < r)
    (hb : diagonal (fun i => (d i : ℂ)) * B =
      (r : ℂ) • (B * diagonal (fun i => (d i : ℂ))))
    (A : Matrix ι ι ℂ) (t : ℝ) :
    weightMask d A t * B = weightMask d (A * B) (t * r) ∧
      B * weightMask d A t = weightMask d (B * A) (t * r) := by
  have ratio (i j k) : d i / d j = d i / d k * (d k / d j) := by
    have hk := (hd k).ne'
    have hj := (hd j).ne'
    field_simp
  have hc (x : ℝ) : x * r = t * r ↔ x = t :=
    ⟨mul_right_cancel₀ hr.ne',fun h => congrArg (· * r) h⟩
  constructor
  · ext i j
    simp only [Matrix.mul_apply,weightMask,Matrix.of_apply]
    have h (k : ι) :
        (if d i / d k = t then A i k else 0) * B k j =
        if d i / d j = t * r then A i k * B k j else 0 := by
      by_cases he : B k j = 0
      · simp [he]
      · rw [ratio i j k,corner_entry hd hb k j he]
        simp only [hc,ite_mul,zero_mul]
    by_cases h0 : d i / d j = t * r <;> simp only [h,h0,ite_true,ite_false,Finset.sum_const_zero]
  · ext i j
    simp only [Matrix.mul_apply,weightMask,Matrix.of_apply]
    have h (k : ι) :
        B i k * (if d k / d j = t then A k j else 0) =
        if d i / d j = t * r then B i k * A k j else 0 := by
      by_cases he : B i k = 0
      · simp [he]
      · rw [ratio i j k,corner_entry hd hb i k he,mul_comm r]
        simp only [hc,mul_ite,mul_zero]
    by_cases h0 : d i / d j = t * r <;> simp only [h,h0,ite_true,ite_false,Finset.sum_const_zero]

theorem corner_mask_commute (hd : ∀ i, 0 < d i) (hr : 0 < r)
    (hb : diagonal (fun i => (d i : ℂ)) * B =
      (r : ℂ) • (B * diagonal (fun i => (d i : ℂ))))
    (hc : A * B = B * A) (t : ℝ) :
    weightMask d A t * B = B * weightMask d A t := by
  obtain ⟨h,h'⟩ := corner_product hd hr hb A t
  rw [h,h',hc]

theorem corner_mask_support (hd : ∀ i, 0 < d i)
    (he : E * diagonal (fun i => (d i : ℂ)) = diagonal (fun i => (d i : ℂ)) * E)
    (hl : E * A = A) (hr : A * E = A) (t : ℝ) :
    E * weightMask d A t = weightMask d A t ∧ weightMask d A t * E = weightMask d A t := by
  have h := corner_product hd (r := 1) zero_lt_one (B := E)
    (by rw [Complex.ofReal_one,one_smul,he]) A t
  rw [hl,hr,mul_one] at h
  exact h.symm

theorem corner_mask_one (hd : ∀ i, 0 < d i)
    (h : ∀ t, weightMask d A t ≠ 0 → t = 1) :
    A * diagonal (fun i => (d i : ℂ)) = diagonal (fun i => (d i : ℂ)) * A := by
  have he : weightMask d A 1 = A := by
    ext i j
    rw [weightMask,of_apply]
    by_cases hij : A i j = 0
    · simp [hij]
    have hn : weightMask d A (d i / d j) ≠ 0 := by
      intro hz
      apply hij
      simpa [weightMask] using congrArg (fun M : Matrix ι ι ℂ => M i j) hz
    simp only [h _ hn,ite_true]
  simpa only [he,Complex.ofReal_one,one_smul] using (corner_mask_shift hd A 1).symm

theorem corner_mask_gram (hd : ∀ i, 0 < d i) (A : Matrix ι ι ℂ) (t : ℝ) :
    weightMask d A t * (weightMask d A t)ᴴ * diagonal (fun i => (d i : ℂ)) =
      diagonal (fun i => (d i : ℂ)) * (weightMask d A t * (weightMask d A t)ᴴ) ∧
    (weightMask d A t)ᴴ * weightMask d A t * diagonal (fun i => (d i : ℂ)) =
      diagonal (fun i => (d i : ℂ)) * ((weightMask d A t)ᴴ * weightMask d A t) := by
  let Z := weightMask d A t
  let P := diagonal (fun i => (d i : ℂ))
  change Z * Zᴴ * P = P * (Z * Zᴴ) ∧ Zᴴ * Z * P = P * (Zᴴ * Z)
  by_cases ht : t = 0
  · have hz : Z = 0 := by
      ext i j
      have hn : d i / d j ≠ t := ht.symm ▸ (div_pos (hd i) (hd j)).ne'
      simp [Z,weightMask,hn]
    simp [hz]
  have hP : Pᴴ = P := by simp [P]
  have h : P * Z = (t : ℂ) • (Z * P) := corner_mask_shift hd A t
  have h' : Zᴴ * P = (t : ℂ) • (P * Zᴴ) := by
    simpa only [conjTranspose_mul,conjTranspose_smul,hP,Complex.star_def,
      Complex.conj_ofReal] using congrArg Matrix.conjTranspose h
  constructor
  · rw [Matrix.mul_assoc,h',← Matrix.mul_assoc P Z,h,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_assoc]
  · have hs : (t : ℂ) • (Zᴴ * Z * P) = (t : ℂ) • (P * (Zᴴ * Z)) := by
      rw [Matrix.mul_assoc,← Matrix.mul_smul,← h,
        ← Matrix.mul_assoc P Zᴴ,← Matrix.smul_mul,← h',Matrix.mul_assoc]
    simpa only [inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr ht)] using
      congrArg (fun M : Matrix ι ι ℂ => (t : ℂ)⁻¹ • M) hs

end QuantumCommon
