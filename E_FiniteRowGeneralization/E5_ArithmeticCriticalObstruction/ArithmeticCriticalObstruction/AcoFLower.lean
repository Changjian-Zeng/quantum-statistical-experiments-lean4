import AcoFMax
import AcoFCatalyst

namespace ArithmeticCriticalObstruction
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker


theorem f_lower {u v : ℝ} (hu : 1 < u) (hv : 0 < v) {d : ℕ}
    (h : CatalyticDim (src u v) (tgt u v) d) :
    ∃ p q : ℕ, 0 < q ∧ p.Coprime q ∧ (p:ℝ)/q = Real.log v / Real.log u ∧ q ≤ d := by
  have hu' : 0 < u := zero_lt_one.trans hu
  have hl : 0 < Real.log 5 / Real.log u :=
    div_pos (Real.log_pos (by norm_num)) (Real.log_pos hu)
  obtain ⟨J,hf,hn,r,S,hJ,hr,hS,hmatch⟩ := f_catalyst
    (X := src u v) (Y := tgt u v) (level u v) (level_pos hu' hv)
    rfl rfl (basic_pd false) (fun i => (basic_diag false i).trans (basic_diag true i).symm) h
  have hz : (tgt u v false) (special,false) (special,true) ≠ 0 := by
    change (basic true) (special,false) (special,true) ≠ 0
    simp [basic,chip,amp,retain_bounds.1.ne']
  let W := fun i => -Real.log (r i) / Real.log u
  have e := f_aux S hS W (Real.log v / Real.log u) _ hl
  suffices ha : ∃ p q : ℕ, 0 < q ∧ p.Coprime q ∧
      (p:ℝ)/q = Real.log v / Real.log u ∧ q ≤ Fintype.card J by
    obtain ⟨p,q,hq,hg,ht,hw⟩ := ha
    exact ⟨p,q,hq,hg,ht,hw.trans hJ⟩
  apply e
  intro i j hij
  obtain ⟨x,y,a,b,hb,hs,h₁,h₂⟩ := hmatch _ _ i j hz hij
  refine ⟨x,y,a,b,hb,hs,?_,?_⟩
  · simpa only [special,pos,Bool.false_eq_true,ite_false,ite_true,zero_add,add_zero,W]
      using f_link hu hv (hr i) (hr a) h₁
  simpa only [special,pos,Bool.false_eq_true,ite_false,ite_true,zero_add,W]
    using f_link hu hv (hr j) (hr b) h₂

end ArithmeticCriticalObstruction
