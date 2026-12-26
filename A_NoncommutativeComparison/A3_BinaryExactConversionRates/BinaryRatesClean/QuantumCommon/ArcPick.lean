import QuantumCommon.ArcTaylorOrbitLayer
import QuantumCommon.ArcSlackHolder

/-! A single spectral level captures a power norm up to the number of
distinct levels. Enlarging its span by a finite-dimensional algebra costs
at most the dimension of that algebra. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert Module
open scoped ComplexOrder
set_option maxHeartbeats 1000000
variable {I : Type} [Fintype I] [DecidableEq I] {M P : Sq I} {p D : ℝ}

def arcMultiplicity (d : I → ℝ) (t : ℝ) : ℕ :=
  (Finset.univ.filter (fun i => d i = t)).card

omit [DecidableEq I] in
theorem arcPick_level [Nonempty I] (d : I → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hp : 1 ≤ p) (hD : 1 ≤ D) (hc : ((Finset.univ.image d).card:ℝ) ≤ D) :
    ∃ t ∈ Set.range d, 0 < arcMultiplicity d t ∧
      (∑ i, d i ^ p) ^ (1/p) ≤ D * ((arcMultiplicity d t : ℝ) ^ (1/p) * t) := by
  classical
  let s := Finset.univ.image d
  let f : ℝ → ℝ := fun t => (arcMultiplicity d t : ℝ) * t^p
  obtain ⟨t,ht,e⟩ := Finset.exists_max_image s f (Finset.univ_nonempty.image d)
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp ht
  have ht' : 0 ≤ t := hi ▸ hd i
  have h : 0 < arcMultiplicity d t :=
    Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  refine ⟨t,⟨i,hi⟩,h,?_⟩
  have hb : ∑ i, d i ^ p ≤ D * f t := by
    have hh (i : I) (_ : i ∈ Finset.univ) : d i ∈ s := Finset.mem_image_of_mem d (Finset.mem_univ _)
    rw [← Finset.sum_fiberwise_of_maps_to hh]
    calc
      _ ≤ ∑ _x ∈ s, f t := by
        apply Finset.sum_le_sum
        intro x hx
        refine le_trans ?_ (e x hx)
        calc
          _ = ∑ _i ∈ Finset.univ.filter (fun i => d i = x), x ^ p :=
            Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2])
          _ ≤ f x := by simp [f,arcMultiplicity]
      _ ≤ D * f t := by
        rw [Finset.sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right hc
        unfold f
        positivity
  have hpp : 0 < p := lt_of_lt_of_le zero_lt_one hp
  refine (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hd i) _) hb
    (by positivity : 0 ≤ 1/p)).trans ?_
  have hf : 0 ≤ f t := by unfold f; positivity
  rw [Real.mul_rpow (zero_le_one.trans hD) hf]
  refine mul_le_mul ?_ ?_ (Real.rpow_nonneg hf _) (zero_le_one.trans hD)
  · simpa only [div_one,Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hD (one_div_le_one_div_of_le zero_lt_one hp)
  · unfold f
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg ht' _),one_div,Real.rpow_rpow_inv ht' hpp.ne']

theorem arcPick_loss {t q a X : ℝ} (hp : 1 ≤ p) (hD : 1 ≤ D) (ht : 0 ≤ t)
    (hq : 0 < q) (ha : 0 ≤ a) (h : a ≤ D*q) (hx : X ≤ D*(q^(1/p)*t)) :
    X * a^(1-1/p) / D^2 ≤ q*t := by
  have hpp : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hs : 0 ≤ 1-1/p := sub_nonneg.mpr ((div_le_iff₀ hpp).mpr (by simpa))
  have hd := zero_lt_one.trans_le hD
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ D*(q^(1/p)*t) * (D*q)^(1-1/p) :=
      mul_le_mul hx (Real.rpow_le_rpow ha h hs) (by positivity) (by positivity)
    _ = D * D^(1-1/p) * (q^(1/p) * q^(1-1/p)) * t := by
      rw [Real.mul_rpow hd.le hq.le]; ring
    _ ≤ q*t * D^2 := by
      rw [← Real.rpow_add hq,add_sub_cancel,Real.rpow_one]
      have h' : D^(1-1/p) ≤ D := by
        simpa using Real.rpow_le_rpow_of_exponent_le hD (sub_le_self 1 (by positivity : 0 ≤ 1/p))
      calc
        _ ≤ D * D * q * t := by gcongr
        _ = _ := by ring

theorem arcPick_trace (hm : M.PosSemidef) (p : ℝ) :
    (mpow M p).trace.re = ∑ i, hm.1.eigenvalues i ^ p := by
  rw [mpow_eq hm.1,trace_mul_cycle,
    show (hm.1.eigenvectorUnitary : Sq I)ᴴ * (hm.1.eigenvectorUnitary : Sq I) = 1 from
      Unitary.coe_star_mul_self hm.1.eigenvectorUnitary,Matrix.one_mul]
  simp [realDiag,Matrix.trace,Complex.re_sum]

theorem arcPick_dimension (S : StarSubalgebra ℂ (Sq I)) (hm : M.PosSemidef) (t : ℝ) :
    finrank ℂ (arcOrbitHigh S hm {t}) ≤ finrank ℂ S * arcMultiplicity hm.1.eigenvalues t := by
  classical
  refine (arcOrbitHull_finrank _ _).trans (Nat.mul_le_mul_left _ ?_)
  unfold arcOrbitSpec
  refine (finrank_range_le_card (R := ℂ) _).trans ?_
  rw [Fintype.card_subtype]
  rfl

theorem arcPick_capture (hm : M.PosSemidef) (hp : P.PosSemidef) (t : ℝ)
    (hf : ∀ i, hm.1.eigenvalues i = t →
      P *ᵥ (hm.1.eigenvectorUnitary : Sq I).col i = (hm.1.eigenvectorUnitary : Sq I).col i) :
    (arcMultiplicity hm.1.eigenvalues t : ℝ)*t ≤ (P*M).trace.re := by
  let U : Sq I := hm.1.eigenvectorUnitary
  let d := hm.1.eigenvalues
  have hdiag (i : I) (hi : d i = t) : (Uᴴ * P * U) i i = 1 := by
    have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self hm.1.eigenvectorUnitary
    rw [Matrix.mul_assoc]
    change (Uᴴ *ᵥ (P *ᵥ U.col i)) i = 1
    rw [hf i hi]
    change (Uᴴ * U) i i = 1
    rw [hu,Matrix.one_apply_eq]
  have he : (P*M).trace.re = ∑ i, ((Uᴴ * P * U) i i).re * d i := by
    conv_lhs => rw [spec_eq hm.1]
    rw [← Matrix.mul_assoc P,trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc]
    simp only [Matrix.trace,diag,realDiag,mul_diagonal,Complex.re_sum,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,U,d]
  rw [he,arcMultiplicity,← nsmul_eq_mul,← Finset.sum_const,Finset.sum_filter]
  apply Finset.sum_le_sum
  intro i _
  split
  · next e => rw [hdiag i e,Complex.one_re,one_mul]; exact le_of_eq e.symm
  · exact mul_nonneg (Complex.nonneg_iff.mp
      ((hp.conjTranspose_mul_mul_same U).diag_nonneg (i:=i))).1 (hm.eigenvalues_nonneg i)

end QuantumCommon
