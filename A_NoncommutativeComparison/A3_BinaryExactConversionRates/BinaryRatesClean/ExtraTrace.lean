import WeightedRead

noncomputable section
namespace RegularBridge
open Real
set_option maxHeartbeats 1400000

theorem extra_trace {D J I : Type} [Fintype D] [Fintype J] [Fintype I]
    {a : I → ℝ} {d : J → ℝ} {q : D → J → I → ℝ} {s v : ℝ}
    (hd : ∀ j, 0 < d j) (ha : ∀ i, 0 ≤ a i) (hq : ∀ k j i, 0 ≤ q k j i)
    (hv : 0 < v) (total : ∑ j, d j = v)
    (row : ∀ k j, ∑ i, q k j i = 1) (col : ∀ i, ∑ k, ∑ j, q k j i = 1)
    (hs : -1 < s) (hu : s < 1) (ne : s ≠ 0) :
    let p := (1-s)⁻¹
    let y := fun k => ∑ j, ∑ i, q k j i * ((d j)^s * a i)
    let L := v^(-s)*(∑ k, (y k)^p)^((1:ℝ)/p)
    let R := (∑ i, (a i)^p)^((1:ℝ)/p)
    (0 < s → L ≤ R) ∧ (s < 0 → R ≤ L) := by
  intro p y L R
  let b := fun k => ∑ j, ∑ i, q k j i * (a i)^p
  have hp : 0 < p := inv_pos.mpr (sub_pos.mpr hu)
  have vp := rpow_nonneg hv.le (-s)
  have y0 (k : D) : 0 ≤ y k :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
      mul_nonneg (hq k j i) (mul_nonneg (rpow_nonneg (hd j).le _) (ha i))
  have b0 (k : D) : 0 ≤ b k :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
      mul_nonneg (hq k j i) (rpow_nonneg (ha i) _)
  have point (k : D) :
      (0 < s → (v^(-s)*y k)^p ≤ b k) ∧ (s < 0 → b k ≤ (v^(-s)*y k)^p) := by
    have mass : ∑ t : J × I, q k t.1 t.2 * d t.1 = v := by
      simp only [Fintype.sum_prod_type, ← Finset.sum_mul,row,one_mul,total]
    have w := weighted_read (s := s) (a := fun t : J × I => a t.2)
      (m := fun t => d t.1) (q := fun t => q k t.1 t.2)
      (fun t => hd t.1) (fun t => ha t.2) (fun t => hq k t.1 t.2)
      hv mass hs hu ne
    simp only [Fintype.sum_prod_type, one_div] at w
    have yn := mul_nonneg vp (y0 k)
    rw [← le_rpow_inv_iff_of_pos yn (b0 k) hp, ← rpow_inv_le_iff_of_pos (b0 k) yn hp]
    exact w
  have sl : 0 ≤ ∑ k, (y k)^p := Finset.sum_nonneg fun k _ => rpow_nonneg (y0 k) _
  have sr : 0 ≤ ∑ i, (a i)^p := Finset.sum_nonneg fun i _ => rpow_nonneg (ha i) _
  have left : L^p = ∑ k, (v^(-s)*y k)^p := by
    dsimp only [L]
    rw [mul_rpow vp (rpow_nonneg sl _),one_div,rpow_inv_rpow sl hp.ne',Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => (mul_rpow vp (y0 k)).symm
  have right : R^p = ∑ k, b k := by
    dsimp only [R,b]
    rw [one_div,rpow_inv_rpow sr hp.ne']
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset J)) (t := (Finset.univ : Finset I))]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,col,one_mul]
  have ln : 0 ≤ L := mul_nonneg vp (rpow_nonneg sl _)
  have rn : 0 ≤ R := rpow_nonneg sr _
  rw [← rpow_le_rpow_iff ln rn hp, ← rpow_le_rpow_iff rn ln hp, left, right]
  exact ⟨fun sp => Finset.sum_le_sum fun k _ => (point k).1 sp,
    fun sn => Finset.sum_le_sum fun k _ => (point k).2 sn⟩

end RegularBridge
#print axioms RegularBridge.extra_trace
