import QuantumSpectral.SplitTest

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {d : ℕ} {J : Type} [Fintype J]

variable {B M X U : Space d} {h : ℝ}


/-- Row-wise Hölder bound. A coordinate with zero weight must have
zero numerator; the block scalar itself can vanish independently. -/
theorem split_weighted_row (x b w : J → ℝ)
    (hx : ∀ j, 0 ≤ x j) (hb : ∀ j, 0 ≤ b j)
    (hw : ∀ j, 0 ≤ w j) (ws : ∑ j, w j = 1)
    (hz : ∀ j, w j = 0 → x j = 0) (hh : h ∈ Ioo (0:ℝ) 1) :
    (∑ j, x j / b j ^ h) ^ ((1:ℝ)/(1-h)) ≤
      ∑ j, (x j / (b j * w j) ^ h) ^ ((1:ℝ)/(1-h)) := by
  let p := 1 / (1 - h)
  let q := h⁻¹
  let f := fun j => x j / (b j * w j)^h
  let g := fun j => w j ^ h
  have p0 : 0 < p := one_div_pos.mpr (sub_pos.mpr hh.2)
  have pq : Real.HolderConjugate p q := by
    refine ⟨?_,p0,inv_pos.mpr hh.1⟩
    simp [p,q]
  have fn (j) : 0 ≤ f j := div_nonneg (hx _) (Real.rpow_nonneg (mul_nonneg (hb _) (hw _)) _)
  have gn (j) : 0 ≤ g j := Real.rpow_nonneg (hw _) _
  have fg (j) : f j * g j = x j / b j ^ h := by
    unfold f g
    rcases (hw j).eq_or_lt with e|e
    · rw [hz j e.symm,zero_div,zero_mul,zero_div]
    rw [Real.mul_rpow (hb j) (hw j),div_mul_eq_div_div,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos e h).ne']
  have gq (j) : g j ^ q = w j := Real.rpow_rpow_inv (hw j) hh.1.ne'
  have v := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ pq
    (fun j _ => fn j) (fun j _ => gn j)
  simp only [fg,gq,ws,Real.one_rpow,mul_one,one_div] at v
  have z := Finset.sum_nonneg (s := Finset.univ) fun j _ => Real.rpow_nonneg (fn j) p
  have t := Real.rpow_le_rpow (Finset.sum_nonneg
    (fun j _ => div_nonneg (hx j) (Real.rpow_nonneg (hb j) h))) v p0.le
  rw [Real.rpow_inv_rpow z p0.ne'] at t
  exact t

theorem split_weight_zero (G : Splitting B J) (U : Space d) (i : Fin d) (j : J)
    (hz : expectation (G.P j) (basisTest U i) = 0) :
    splitTest G U (i,j) = 0 := by
  have ps := split_pos G U (i,j)
  apply ps.trace_eq_zero_iff.mp
  apply Complex.ext
  · change (G.P j * basisTest U i * G.P j).trace.re = 0
    rw [trace_mul_cycle,G.idem]
    exact hz
  exact (Complex.nonneg_iff.mp ps.trace_nonneg).2.symm

theorem split_weighted_basis (G : Splitting B J) (pb : B.PosSemidef) (pm : M.PosSemidef)
    (hu : U * Uᴴ = 1) (hh : h ∈ Ioo (0:ℝ) 1) (i : Fin d) :
    (expectation (tilt B M h) (basisTest U i)) ^ ((1:ℝ)/(1-h)) ≤
      (Fintype.card J:ℝ) ^ ((1:ℝ)/(1-h)) *
      ∑ j, (expectation M (splitTest G U (i,j)) / (expectation B (splitTest G U (i,j)))^h)
        ^ ((1:ℝ)/(1-h)) := by
  have pd : (tilt B M h).PosSemidef := by
    have u := pm.mul_mul_conjTranspose_same (matPosRpow B (-h/2))
    rwa [(isPSD_matPosRpow pb.isHermitian _).1.eq] at u
  have z := Real.rpow_le_rpow
    (expectation_positive pd (show (basisTest U i).PosSemidef from posSemidef_vecMulVec_self_star _))
    (split_cost G pd U i) (one_div_pos.mpr (sub_pos.mpr hh.2)).le
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Finset.sum_nonneg (fun _ _ =>
    expectation_positive pd (split_pos G U _)))] at z
  refine z.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  simp only [split_tilt G pb M U hh.1,split_label]
  refine split_weighted_row (fun j => expectation M (splitTest G U (i,j))) G.b
    (fun j => expectation (G.P j) (basisTest U i))
    (fun _ => expectation_positive pm (split_pos G U _)) G.nonneg ?_
    (split_mass G hu i) ?_ hh
  · intro j
    apply expectation_positive _ (show (basisTest U i).PosSemidef from posSemidef_vecMulVec_self_star _)
    simpa only [G.herm,G.idem] using Matrix.posSemidef_self_mul_conjTranspose (G.P j)
  · intro j hj
    rw [split_weight_zero G U i j hj,expectation,Matrix.mul_zero,Matrix.trace_zero,Complex.zero_re]

theorem split_weighted_table (G : Splitting B J) (pb : B.PosSemidef) (pm : M.PosSemidef)
    (hu : U * Uᴴ = 1) (hh : h ∈ Ioo (0:ℝ) 1)
    (cap : ∑ a, (expectation M (splitTest G U a) / (expectation B (splitTest G U a))^h)
      ^ ((1:ℝ)/(1-h)) ≤ 1) :
    ∑ i, (expectation (tilt B M h) (basisTest U i)) ^ ((1:ℝ)/(1-h)) ≤
      (Fintype.card J:ℝ) ^ ((1:ℝ)/(1-h)) := by
  rw [Fintype.sum_prod_type] at cap
  refine (Finset.sum_le_sum (fun i _ => split_weighted_basis G pb pm hu hh i)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (Real.rpow_nonneg (Nat.cast_nonneg _) _) cap

end QuantumSpectral
