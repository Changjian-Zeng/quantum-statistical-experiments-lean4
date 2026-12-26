import QuantumCommon.AltHellyFrame

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}

theorem altFrame_upper {A : Sq I} (ha : A.IsHermitian) {t : ℝ}
    (h : ((t : ℂ) • (1 : Sq I) - A).PosSemidef) (i : I) : ha.eigenvalues i ≤ t := by
  let e := ha.eigenvectorBasis i
  have he : star e.ofLp ⬝ᵥ e.ofLp = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K, show ‖e‖ = 1 from ha.eigenvectorBasis.orthonormal.1 i]
    simp
  have hp := (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg e.ofLp)).1
  rw [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,he,
    smul_eq_mul,mul_one,Complex.sub_re,Complex.ofReal_re,sub_nonneg] at hp
  rw [ha.eigenvalues_eq]
  exact hp

theorem altFrame_power (hx : (X 0).PosSemidef) (u : WinFace X) (n : ℕ)
    (w : WinFace (fun i => tensorPowerMat (X i) n)) :
    altMinimum u ^ n ≤ altMinimum w ∧ altMaximum w ≤ altMaximum u ^ n := by
  obtain ⟨hl,hu⟩ := altFrame_bounds hx.1 u
  have hd := winMoment_support_power (altMinimum_pos u) hl n
  have ht := indexOrder_tensor_mono hx hu n
  have he : tensorPowerMat ((altMaximum u : ℂ) • binFlagProj (X 0)) n =
      ((altMaximum u ^ n : ℝ) : ℂ) • binFlagProj (tensorPowerMat (X 0) n) := by
    rw [binFlagProj_power]
    ext x y : 1
    simp only [tensorPowerMat_apply,Matrix.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin,Complex.ofReal_pow]
  rw [he,altFrame_support w] at ht
  have hh := ht.conjTranspose_mul_mul_same w.U
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    ← Matrix.mul_assoc w.Uᴴ w.U,w.hu,Matrix.one_mul,w.hu] at hh
  exact ⟨(Finset.le_inf'_iff _ _).mpr fun i _ =>
      binPadding_eigen_lower w.weakPos.1 (winMoment_compress hd (w.fixed 0) w.weakPos) i,
    (Finset.sup'_le_iff _ _).mpr fun i _ => altFrame_upper w.weakPos.1 hh i⟩

/-- A sufficient scale in terms of two single-copy eigenvalues, independent
    of the choice of frames on either tensor power. -/
theorem altScale_ratio (hx : (X 0).PosSemidef) (hy : (Y 0).PosSemidef)
    (u : WinFace X) (v : WinFace Y) (n m : ℕ)
    (a : WinFace (fun i => tensorPowerMat (X i) n))
    (b : WinFace (fun i => tensorPowerMat (Y i) m)) :
    altScale a b ≤ max 1 (altMaximum u ^ n / altMinimum v ^ m) := by
  apply max_le_max le_rfl
  refine (div_le_div_of_nonneg_right (altFrame_power hx u n a).2 (altMinimum_pos b).le).trans ?_
  exact div_le_div_of_nonneg_left (pow_pos (altMaximum_pos u) n).le
    (pow_pos (altMinimum_pos v) m) (altFrame_power hy v m b).1

theorem altScale_ratio_meets (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : WinFace X) (v : WinFace Y) (n m : ℕ)
    (a : WinFace (fun i => tensorPowerMat (X i) n))
    (b : WinFace (fun i => tensorPowerMat (Y i) m)) :
    ∃ Ψ, WinMeets a b Ψ (max 1 (altMaximum u ^ n / altMinimum v ^ m)) := by
  have hs (i) := tensorPowerMat_isQuantumState (hx i) n
  have ht (i) := tensorPowerMat_isQuantumState (hy i) m
  obtain ⟨C,hC⟩ := altDomain_nonempty hs ht a b
  obtain ⟨Ψ,_,ha,_⟩ := winSDP_iff.mp hC
  exact ⟨Ψ,altScale_each (hs 0).1 (ht 0).1 a b Ψ ha
    (altScale_ratio (hx 0).1 (hy 0).1 u v n m a b)⟩

end QuantumCommon
