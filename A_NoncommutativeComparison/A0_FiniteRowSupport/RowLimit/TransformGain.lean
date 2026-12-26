import TransformScale

noncomputable section
namespace RowTransform
open QuantumCommon RowLists ListSpectrum RowCompare
open scoped Classical ENNReal
set_option maxHeartbeats 2500000
variable {T : Type} {X : Table T}

def delta (s : Scale X) (A B Z : System X) :=
  V s (A*Z+B) - V s (A+B)

def influence [Fintype T] (s : Scale X) (A B : System X) := delta s A B (U s)

variable [Fintype T] (s : Scale X)

theorem unit_total : totalMass (U s) = 1 := total_lift _

omit [Fintype T] in
theorem val_nonneg (A : System X) : 0 ≤ V s A := by
  rw [← s.zero]
  exact s.mono.monotone (s.hf.pos _ (rep A).property)

omit [Fintype T] in
theorem delta_mono (A B : System X) {Z W : System X}
    (hz : totalMass Z = 1) (hw : totalMass W = 1) (h : V s Z ≤ V s W) :
    delta s A B Z ≤ delta s A B W := by
  obtain ⟨Y,rfl⟩ := as_record hz
  obtain ⟨D,rfl⟩ := as_record hw
  let R := A*record Y+B
  let S := A*record D+B
  have m : totalMass R = totalMass S := by
    simp only [R,S,total_sum,total_prod,total_lift]
  have u := (rep_record R).symm
  have v := (rep_record S).symm
  change record (rep R) = inverse R * (A*record Y+B) at u
  rw [mul_add,← mul_assoc] at u
  change record (rep R) = inverse R*A*record Y + inverse R*B at u
  rw [← inverse_eq m] at v
  change record (rep S) = inverse R * (A*record D+B) at v
  rw [mul_add,← mul_assoc] at v
  have b := s.mono.le_iff_le.mp h
  rw [score_record s.hf.toNormalized,score_record s.hf.toNormalized] at b
  have c := s.hf.bound _ _ _ _ Y.property D.property (rep R).property (rep S).property
    (inverse R*A) (inverse R*B) u v b
  exact sub_le_sub (show V s R ≤ V s S from s.mono.monotone c.1) le_rfl

theorem delta_pos (A B : System X) {Z : System X} (hz : totalMass Z = 1) :
    0 ≤ delta s A B Z := by
  have e := delta_mono s A B (total_one _) hz
    (by rw [val_one]; exact val_nonneg s _)
  simpa only [delta,mul_one,sub_self] using e

theorem delta_product (A B : System X) {Z W : System X}
    (hz : totalMass Z = 1) (hw : totalMass W = 1) :
    delta s A B (Z*W) = delta s A B W + delta s A B Z * J s W := by
  have h := val_exchange s (A := A*Z*W) (B := A*W) (C := B) (D := B*W)
    (by simp only [total_prod,hz,mul_one])
    (by rw [total_prod,hw,mul_one])
  rw [← add_mul,← add_mul,val_prod,val_prod] at h
  unfold delta J
  rw [← mul_assoc]
  linarith

theorem delta_exponential (hd : s.d ≠ 0) (A B : System X) {Z : System X}
    (hz : totalMass Z = 1) : delta s A B Z = influence s A B * V s Z := by
  have e := delta_product s A B hz (unit_total s)
  have k := delta_product s A B (unit_total s) hz
  rw [mul_comm] at k
  unfold J at e k
  rw [val_source] at e
  unfold influence
  apply mul_left_cancel₀ hd
  linarith

end RowTransform

#print axioms RowTransform.delta
#print axioms RowTransform.influence
#print axioms RowTransform.unit_total
#print axioms RowTransform.val_nonneg
#print axioms RowTransform.delta_mono
#print axioms RowTransform.delta_pos
#print axioms RowTransform.delta_product
#print axioms RowTransform.delta_exponential
