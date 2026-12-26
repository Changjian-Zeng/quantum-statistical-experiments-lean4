import SpectralCells
noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real Filter Topology
open scoped MatrixOrder ComplexOrder
variable {H : Type} [Fintype H] [DecidableEq H] {A B : Mat H}

theorem effect_square {E : Mat H} (h : BinaryEffect E) : (E-E*E).PosSemidef := by
  have a := h.2.conjTranspose_mul_mul_same E
  have b := h.1.conjTranspose_mul_mul_same (1-E)
  have e : Eᴴ * (1-E) * E + (1-E)ᴴ * E * (1-E) = E - E*E := by
    rw [h.1.isHermitian.eq,h.2.isHermitian.eq]
    noncomm_ring
  exact e ▸ a.add b

theorem frame_square {U V E : Mat H} {a : H → ℝ} (h : BinaryEffect E) (v : V * Vᴴ = 1)
    (e : A = spectralFrame U a) :
    (E*E*A).trace.re = ∑ i, ∑ j, a i * ‖(Uᴴ*E*V) i j‖^2 := by
  have f : E*E = spectralFrame (E*V) (fun _ => 1) := by
    simp only [spectralFrame,Complex.ofReal_one,diagonal_one,Matrix.mul_one,
      conjTranspose_mul,h.1.isHermitian.eq]
    rw [← Matrix.mul_assoc,Matrix.mul_assoc E V,v,Matrix.mul_one]
  rw [trace_mul_comm,f,e,frame_trace]
  simp only [mul_one,Matrix.mul_assoc]

theorem frame_error {U V E : Mat H} {a : H → ℝ} (ha : A.PosSemidef)
    (h : BinaryEffect E) (v : V * Vᴴ = 1) (e : A = spectralFrame U a) :
    ∑ i, ∑ j, a i * ‖(Uᴴ*E*V) i j‖^2 ≤ (E*A).trace.re := by
  have u := (Complex.nonneg_iff.mp (positive_trace_product (effect_square h) ha).1).1
  rw [Matrix.sub_mul,trace_sub,Complex.sub_re,frame_square h v e] at u
  exact sub_nonneg.mp u

theorem cell_floor {U V E : Mat H} {a b : H → ℝ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) (h : BinaryEffect E)
    (u : U*Uᴴ = 1) (v : V*Vᴴ = 1) (e : A = spectralFrame U a) (f : B = spectralFrame V b)
    (pa : ∀ i, 0 < a i) (pb : ∀ i, 0 < b i) :
    cellSum U V a b harmonic ≤ (E*B).trace.re + ((1-E)*A).trace.re := by
  have he : BinaryEffect (1-E) := ⟨h.2,by simpa using h.1⟩
  refine le_trans ?_ (add_le_add (frame_error hb h u f) (frame_error ha he v e))
  rw [Finset.sum_comm (f := fun j i => b j * ‖(Vᴴ*E*U) j i‖^2),← Finset.sum_add_distrib]
  have t : (Uᴴ*E*V)ᴴ = Vᴴ*E*U := by
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,h.1.isHermitian.eq,
      Matrix.mul_assoc]
  have g : Uᴴ*V = Uᴴ*E*V + Uᴴ*(1-E)*V := by
    rw [← Matrix.add_mul,← Matrix.mul_add,add_sub_cancel,Matrix.mul_one]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [g, Matrix.add_apply,← t,conjTranspose_apply,norm_star]
  exact harmonic_split (pa i) (pb j) _ _

theorem word_floor (ha : IsFaithfulState A) (hb : IsFaithfulState B)
    (n : ℕ) (M : Test Bool (Fin n → H)) :
    wordCells ha.1 hb.1 n harmonic ≤
      (1 - (M.op true * tensorPowerMat B n).trace.re) +
      (1 - (M.op false * tensorPowerMat A n).trace.re) := by
  have p := tensorPowerMat_isFaithfulState ha n
  have q := tensorPowerMat_isFaithfulState hb n
  have t := M.total
  rw [Fintype.sum_bool] at t
  have l : M.op false = 1 - M.op true := eq_sub_of_add_eq ((add_comm _ _).trans t)
  have he : ∀ {X : Mat H} (h : X.PosDef), tensorPowerMat X n =
      spectralFrame (tensorPowerMat h.isHermitian.eigenvectorUnitary.val n)
        (prodLaw h.isHermitian.eigenvalues n) :=
    fun h => (congrArg (fun W => tensorPowerMat W n) h.isHermitian.spectral_theorem).trans
      (frame_word _ _ _)
  have r {X : Mat H} (h : X.PosDef) : tensorPowerMat h.isHermitian.eigenvectorUnitary.val n *
      (tensorPowerMat h.isHermitian.eigenvectorUnitary.val n)ᴴ = 1 := by
    rw [tensorPowerMat_conjTranspose,tensorPowerMat_mul,
      show h.isHermitian.eigenvectorUnitary.val * h.isHermitian.eigenvectorUnitary.valᴴ = 1
        from h.isHermitian.eigenvectorUnitary.property.2,tensorPowerMat_one]
  have a := cell_floor p.1.posSemidef q.1.posSemidef (M.effect false) (r ha.1) (r hb.1)
    (he ha.1) (he hb.1) (fun x => Finset.prod_pos fun i _ => ha.1.eigenvalues_pos (x i))
    (fun x => Finset.prod_pos fun i _ => hb.1.eigenvalues_pos (x i))
  refine a.trans_eq (congrArg₂ (· + ·) ?_ ?_)
  · rw [l,Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re,q.2,Complex.one_re]
  · rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re,p.2,Complex.one_re]

end MultipleDecisions
