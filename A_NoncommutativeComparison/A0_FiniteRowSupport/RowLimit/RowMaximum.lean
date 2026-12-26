import MaximumLimit

noncomputable section
namespace RowMaximum
open QuantumCommon RowLists ListSpectrum RowCompare RowTransform Filter
open scoped Classical
set_option maxHeartbeats 1800000
variable {T : Type} {X : Table T}

open RowSpectrum
variable [Fintype T] {f : Table T → ℝ}

theorem peak_test (hx : shared X) (hf : Stable X f) (hp : PeakRule X f)
    {Y : Table T} (hy : Y ∈ domain X) (h : 0 < f Y) :
    ∃ g, basic X g ∧ 0 < g X ∧ f Y = g Y / g X := by
  let p := selected hx hf hp
  have a : p.reading (lift X X (domain_origin hx)) = 1 :=
    (selected_eq hx hf hp (domain_origin hx)).trans hf.unit
  have b : p.reading (lift X Y hy) = f Y := selected_eq hx hf hp hy
  have t := zero_lt_one.trans_eq a.symm
  obtain ⟨i,w,q,hq,r,law⟩ := p.parameters _ t
  have s := (p.level_peak hq law _ _ t).symm.trans a
  have u := b.symm.trans (p.level_peak hq law Y hy (h.trans_eq b.symm))
  have z : 0 < peak i w X := pos_of_mul_pos_right (zero_lt_one.trans_eq s.symm) hq.le
  refine ⟨peak i w,Or.inr ⟨i,w,p.admitted hx hq law,r,Or.inr (Or.inl rfl)⟩,z,?_⟩
  rw [u,eq_div_iff z.ne',mul_right_comm,s,one_mul]

end RowMaximum

#print axioms RowMaximum.peak_test