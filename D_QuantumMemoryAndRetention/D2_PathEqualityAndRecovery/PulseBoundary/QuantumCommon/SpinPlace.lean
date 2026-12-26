import QuantumCommon.SpinForest

noncomputable section
namespace QuantumCommon

open Matrix

abbrev spinSpace (n : ℕ) := Σ b : Fin (n/2 + 1), Fin (n - 2*b.val + 1)

variable {n : ℕ}

theorem spin_space_ext {x y : spinSpace n} (hx : x.1.val = y.1.val)
    (hy : x.2.val = y.2.val) : x = y := by
  obtain ⟨a,u⟩ := x
  obtain ⟨b,v⟩ := y
  have he : a = b := Fin.ext hx
  subst b
  have hu : u = v := Fin.ext hy
  rw [hu]

variable (F : SpinForest n)

def spinSlot (i : F.I) (k : Fin (F.d i + 1)) : spinSpace n :=
  ⟨⟨F.z i, by have := F.size i; omega⟩, ⟨k.val, by have := F.size i; simp only; omega⟩⟩

theorem spin_slot_injective (i : F.I) : Function.Injective (spinSlot F i) := by
  intro k l hk
  exact Fin.ext (congrArg (fun x : spinSpace n => x.2.val) hk)

theorem spin_slot_range (i : F.I) (x : spinSpace n) (h : F.z i = x.1.val) :
    ∃ k, x = spinSlot F i k := by
  let k : Fin (F.d i + 1) := ⟨x.2.val, by have := F.size i; have := x.2.isLt; omega⟩
  exact ⟨k, spin_space_ext h.symm rfl⟩

def spinPlace (i : F.I) : Matrix (spinSpace n) (Fin (F.d i+1)) ℂ :=
  (1 : Matrix (spinSpace n) (spinSpace n) ℂ).submatrix id (spinSlot F i)

theorem spin_place_apply (i : F.I) (x : spinSpace n) (k : Fin (F.d i+1)) :
    spinPlace F i x k = if x = spinSlot F i k then 1 else 0 := by
  rw [spinPlace, Matrix.submatrix_apply, Matrix.one_apply, id_eq]

theorem spin_place_unit (i : F.I) : (spinPlace F i)ᴴ * spinPlace F i = 1 := by
  rw [spinPlace, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one,
    spin_sub_product, Matrix.one_mul]
  ext k l
  simp only [Matrix.submatrix_apply, Matrix.one_apply, (spin_slot_injective F i).eq_iff]

theorem spin_place_orthogonal {i j : F.I} (h : F.z i ≠ F.z j) :
    (spinPlace F i)ᴴ * spinPlace F j = 0 := by
  rw [spinPlace, spinPlace, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one,
    spin_sub_product, Matrix.one_mul]
  ext k l
  have he : spinSlot F i k ≠ spinSlot F j l :=
    fun hkl => h (congrArg (fun x : spinSpace n => x.1.val) hkl)
  rw [Matrix.submatrix_apply, Matrix.one_apply, ite_eq_right he, Matrix.zero_apply]

theorem spin_place_block (i : F.I) (x y : spinSpace n) :
    (spinPlace F i * (spinPlace F i)ᴴ) x y =
      if F.z i = x.1.val then (1 : Matrix (spinSpace n) (spinSpace n) ℂ) x y else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : F.z i = x.1.val
  · rw [ite_eq_left h]
    obtain ⟨k,hk⟩ := spin_slot_range F i x h
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
    · by_cases hxy : x = y
      · subst y
        simp [spin_place_apply, hk]
      · have hy : y ≠ spinSlot F i k := fun he => hxy (hk.trans he.symm)
        simp [spin_place_apply, hy, hxy]
    · intro l _ hl
      have he : x ≠ spinSlot F i l := fun e => hl (spin_slot_injective F i (e.symm.trans hk))
      rw [spin_place_apply, ite_eq_right he, zero_mul]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro k _
    have he : x ≠ spinSlot F i k := fun e =>
      h (congrArg (fun z : spinSpace n => z.1.val) e.symm)
    rw [spin_place_apply, ite_eq_right he, zero_mul]

theorem spin_place_full :
    ∑ i, (spinMult n (F.z i) : ℂ)⁻¹ • (spinPlace F i * (spinPlace F i)ᴴ) = 1 := by
  ext x y
  let b := x.1.val
  have hb : 2*b ≤ n := by unfold b; have := x.1.isLt; omega
  have hp : 0 < spinMult n b := by
    have hr := spin_mult_pos hb
    rw [← spin_mult_real n b hb] at hr
    exact_mod_cast hr
  have hn : (spinMult n b : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hcount : (Finset.univ.filter (fun i => F.z i = b)).card = spinMult n b := by
    simpa only [Finset.sum_boole, Nat.cast_id] using F.count b hb
  rw [Matrix.sum_apply]
  calc
    _ = ∑ i, if F.z i = b then (spinMult n b : ℂ)⁻¹ *
        (1 : Matrix (spinSpace n) (spinSpace n) ℂ) x y else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.smul_apply, smul_eq_mul, spin_place_block]
      by_cases he : F.z i = b
      · rw [ite_eq_left he, ite_eq_left he, he]
      · rw [ite_eq_right he, ite_eq_right he, mul_zero]
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const, hcount, nsmul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

end QuantumCommon
