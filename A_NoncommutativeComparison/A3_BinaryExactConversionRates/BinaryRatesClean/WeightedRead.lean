import BridgeAudit

noncomputable section
namespace RegularBridge
open Real
set_option maxHeartbeats 1000000

theorem weighted_read {D : Type} [Fintype D] {a m q : D → ℝ} {s v : ℝ}
    (hm : ∀ i, 0 < m i) (ha : ∀ i, 0 ≤ a i) (hq : ∀ i, 0 ≤ q i)
    (hv : 0 < v) (total : ∑ i, q i * m i = v)
    (_hs : -1 < s) (hu : s < 1) (ne : s ≠ 0) :
    let p := (1-s)⁻¹
    let L := v^(-s) * ∑ i, q i * ((m i)^s * a i)
    let R := (∑ i, q i * (a i)^p)^((1:ℝ)/p)
    (0 < s → L ≤ R) ∧ (s < 0 → R ≤ L) := by
  intro p L R
  let u := fun i => m i / v
  let w := fun i => q i * u i
  let z := fun i => u i ^ (s-1) * a i
  have up i : 0 < u i := div_pos (hm i) hv
  have w0 (i : D) (_ : i ∈ Finset.univ) : 0 ≤ w i := mul_nonneg (hq i) (up i).le
  have wt : ∑ i, w i = 1 := by
    simp only [w,u,← mul_div_assoc,← Finset.sum_div,total,div_self hv.ne']
  have z0 (i : D) (_ : i ∈ Finset.univ) : z i ∈ Set.Ici (0:ℝ) :=
    mul_nonneg (rpow_nonneg (up i).le _) (ha i)
  have hp : 0 < p := inv_pos.mpr (sub_pos.mpr hu)
  have l : (∑ i, w i • z i) = L := by
    dsimp only [L]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_eq_mul]
    dsimp only [w,z]
    rw [rpow_sub_one (up i).ne']
    calc
      _ = q i * ((u i)^s * a i) := by have := up i; field_simp
      _ = _ := by rw [show u i = m i/v by rfl,div_rpow (hm i).le hv.le,rpow_neg hv.le]; ring
  have ln : 0 ≤ L := by
    rw [← l]
    exact Finset.sum_nonneg fun i hi => mul_nonneg (w0 i hi) (z0 i hi)
  have r0 : 0 ≤ ∑ i, q i * (a i)^p :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hq i) (rpow_nonneg (ha i) _)
  have rn : 0 ≤ R := rpow_nonneg r0 _
  have r : (∑ i, w i • (z i)^p) = R^p := by
    dsimp only [R]
    rw [one_div,rpow_inv_rpow r0 hp.ne']
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_eq_mul]
    dsimp only [w,z]
    rw [mul_rpow (rpow_nonneg (up i).le _) (ha i),← rpow_mul (up i).le,
      show (s-1)*p = -1 by dsimp [p]; field_simp; ring, rpow_neg_one]
    have := up i
    field_simp
  rcases ne.lt_or_gt with hs|hs
  · refine ⟨fun pos => False.elim (hs.not_ge pos.le),fun _ => ?_⟩
    have b : p ≤ 1 := (inv_le_one_of_one_le₀ (by linarith : 1 ≤ 1-s))
    rw [← rpow_le_rpow_iff rn ln hp,← r,← l]
    exact (concaveOn_rpow hp.le b).le_map_sum w0 wt z0
  · refine ⟨fun _ => ?_, fun neg => False.elim (hs.not_ge neg.le)⟩
    have b : 1 ≤ p := (one_le_inv₀ (sub_pos.mpr hu)).mpr (by linarith)
    rw [← rpow_le_rpow_iff ln rn hp,← r,← l]
    exact (convexOn_rpow b).map_sum_le w0 wt z0

end RegularBridge
#print axioms RegularBridge.weighted_read
