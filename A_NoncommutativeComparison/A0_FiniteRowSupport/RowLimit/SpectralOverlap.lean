import SpectralRows

noncomputable section
namespace ListSpectrum
open QuantumCommon RowLists
set_option maxHeartbeats 1200000
variable {T : Type}

def overlap (X : Table T) (i j : T) : ℝ :=
  ∑ a, Real.sqrt (X.row i a * X.row j a)

theorem overlap_pos {X : Table T} (h : shared X) (i j : T) : 0 < overlap X i j := by
  obtain ⟨a,ha⟩ := h
  exact Finset.sum_pos' (fun b _ => Real.sqrt_nonneg _)
    ⟨a,Finset.mem_univ a,Real.sqrt_pos_of_pos
      (mul_pos (lt_of_le_of_ne (X.nonneg i a) (ha i).symm)
        (lt_of_le_of_ne (X.nonneg j a) (ha j).symm))⟩

theorem overlap_lt {X : Table T} {i j : T} (h : X.row i ≠ X.row j) :
    overlap X i j < 1 := by
  obtain ⟨b,hb⟩ := Function.ne_iff.mp h
  calc
    _ < ∑ a, (X.row i a + X.row j a)/2 := by
      refine Finset.sum_lt_sum (fun a _ => ?_) ⟨b,Finset.mem_univ _,?_⟩
      · rw [Real.sqrt_mul (X.nonneg i a)]
        nlinarith [sq_nonneg (Real.sqrt (X.row i a) - Real.sqrt (X.row j a)),
          Real.sq_sqrt (X.nonneg i a),Real.sq_sqrt (X.nonneg j a)]
      rw [Real.sqrt_mul (X.nonneg i b)]
      have hc := mt (Real.sqrt_inj (X.nonneg i b) (X.nonneg j b)).mp hb
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hc),
        Real.sq_sqrt (X.nonneg i b),Real.sq_sqrt (X.nonneg j b)]
    _ = 1 := by rw [← Finset.sum_div,Finset.sum_add_distrib,X.norm,X.norm]; norm_num

theorem overlap_word (X : Table T) (n : ℕ) (i j : T) :
    overlap (word X n) i j = overlap X i j ^ n := by
  have h := Fintype.prod_sum (fun (_ : Fin n) (a : X.I) =>
    Real.sqrt (X.row i a * X.row j a))
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  unfold overlap
  rw [h]
  refine Finset.sum_congr rfl fun a _ => ?_
  change Fin n → X.I at a
  change Real.sqrt ((∏ k, X.row i (a k)) * ∏ k, X.row j (a k)) = _
  rw [← Finset.prod_mul_distrib]
  apply Real.sqrt_prod
  exact fun k _ => mul_nonneg (X.nonneg _ _) (X.nonneg _ _)

theorem atom_bound {X Y : Table T} (h : weaker Y X) (k : X.I) (i j : T)
    {a : ℝ} (ha : 0 ≤ a) (hi : a ≤ X.row i k) (hj : a ≤ X.row j k) :
    a ≤ overlap Y i j := by
  obtain ⟨K,pos,norm,row⟩ := h
  have bound (t : T) (ht : a ≤ X.row t k) (b : Y.I) : K b k * a ≤ Y.row t b := by
    rw [← row]
    exact (mul_le_mul_of_nonneg_left ht (pos _ _)).trans
      (Finset.single_le_sum (f := fun c => K b c * X.row t c)
        (fun c _ => mul_nonneg (pos _ _) (X.nonneg _ _)) (Finset.mem_univ k))
  calc
    a = ∑ b, K b k * a := by rw [← Finset.sum_mul,norm,one_mul]
    _ ≤ overlap Y i j := by
      refine Finset.sum_le_sum fun b _ => Real.le_sqrt_of_sq_le ?_
      rw [sq]
      exact mul_le_mul (bound i hi _) (bound j hj _) (mul_nonneg (pos _ _) ha)
        (Y.nonneg _ _)

end ListSpectrum

#print axioms ListSpectrum.overlap
#print axioms ListSpectrum.overlap_pos
#print axioms ListSpectrum.overlap_lt
#print axioms ListSpectrum.overlap_word
#print axioms ListSpectrum.atom_bound
