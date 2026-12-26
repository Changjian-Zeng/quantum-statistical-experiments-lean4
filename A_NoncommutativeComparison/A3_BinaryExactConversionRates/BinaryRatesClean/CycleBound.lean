import PowerReading

noncomputable section
namespace SingleSign
open Matrix QuantumCommon QCert BlockDiagMemory Filter Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1800000

def CycleCopies (c : ℕ → ℂ) : Prop :=
  ∀ d N : ℕ, ∃ H : Sq (Fin N × Fin d), H.PosSemidef ∧
    (∀ r t : Fin N, r ≠ t → ∀ i j : Fin d, H (r,i) (t,j) = c (i.val + j.val + 1)) ∧
    ∀ r : Fin N, ∀ i j : Fin d, ‖H (r,i) (r,j)‖ ≤ 1

theorem copy_sum_pos {d N : ℕ} {H : Sq (Fin N × Fin d)} (hh : H.PosSemidef) :
    (Matrix.of (fun i j : Fin d => ∑ r : Fin N, ∑ t : Fin N, H (r,i) (t,j))).PosSemidef := by
  let V : Matrix (Fin d) (Fin N × Fin d) ℂ :=
    Matrix.of (fun i p => if i = p.2 then 1 else 0)
  have e : V * H * Vᴴ =
      Matrix.of (fun i j : Fin d => ∑ r : Fin N, ∑ t : Fin N, H (r,i) (t,j)) := by
    ext i j : 1
    simp [V, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite]
    rw [Finset.sum_comm]
  rw [← e]
  exact hh.mul_mul_conjTranspose_same V

theorem copy_bound {N : ℕ} (hn : 0 < N) (z : ℂ) (A : Fin N → Fin N → ℂ)
    (ho : ∀ i j, i ≠ j → A i j = z) (hd : ∀ i, ‖A i i‖ ≤ 1) :
    ‖((N:ℝ)^2)⁻¹ • (∑ i, ∑ j, A i j) - z‖ ≤ (1 + ‖z‖) / (N:ℝ) := by
  have hn' : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  have diag (i : Fin N) : (∑ j, (A i j - z)) = A i i - z := by
    rw [Finset.sum_eq_single i]
    · intro j _ h
      rw [ho i j h.symm, sub_self]
    · simp
  have coeff : (∑ _ : Fin N, ∑ _ : Fin N, z) = (N:ℝ)^2 • z := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, sq, mul_smul,
      Nat.cast_smul_eq_nsmul]
  have e : (∑ i, ∑ j, A i j) - (N:ℝ)^2 • z = ∑ i, (A i i - z) := by
    rw [← coeff, ← Finset.sum_sub_distrib]
    simp only [← Finset.sum_sub_distrib, diag]
  have cut : ‖∑ i, (A i i - z)‖ ≤ (N:ℝ) * (1 + ‖z‖) := by
    apply le_trans (norm_sum_le _ _)
    have b := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
      (norm_sub_le (A i i) z).trans (add_le_add (hd i) le_rfl))
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using b
  have reduced : ((N:ℝ)^2)⁻¹ • (∑ i, ∑ j, A i j) - z =
      ((N:ℝ)^2)⁻¹ • ∑ i, (A i i - z) := by
    rw [← e, smul_sub, inv_smul_smul₀ (pow_ne_zero 2 hn'.ne')]
  rw [reduced, norm_smul, Real.norm_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left cut (by positivity : 0 ≤ ((N:ℝ)^2)⁻¹)).trans
  exact le_of_eq (by field_simp)

theorem cycle_positive {c : ℕ → ℂ} (h : CycleCopies c) (d : ℕ) :
    (Matrix.of (fun i j : Fin d => c (i.val + j.val + 1))).PosSemidef := by
  choose H hp ho hd using h d
  let M (N : ℕ) : Sq (Fin d) := ((N:ℝ)^2)⁻¹ •
    Matrix.of (fun i j : Fin d => ∑ r : Fin N, ∑ t : Fin N, H N (r,i) (t,j))
  have mp (N : ℕ) : (M N).PosSemidef :=
    (copy_sum_pos (hp N)).smul (by positivity : 0 ≤ ((N:ℝ)^2)⁻¹)
  have lim : Tendsto M atTop (𝓝 (Matrix.of (fun i j : Fin d => c (i.val + j.val + 1)))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    let z := c (i.val + j.val + 1)
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
      ((tendsto_const_nhds (x:=1 + ‖z‖)).div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_gt_atTop 0] with N hn
    exact copy_bound hn z (fun r t => H N (r,i) (t,j)) (fun r t ne => ho N r t ne i j)
      (fun r => hd N r i j)
  exact Matrix.nonneg_iff_posSemidef.mp
    (ge_of_tendsto lim (Eventually.of_forall fun n => (mp n).nonneg))

end SingleSign

#print axioms SingleSign.CycleCopies
#print axioms SingleSign.copy_sum_pos
#print axioms SingleSign.copy_bound
#print axioms SingleSign.cycle_positive
