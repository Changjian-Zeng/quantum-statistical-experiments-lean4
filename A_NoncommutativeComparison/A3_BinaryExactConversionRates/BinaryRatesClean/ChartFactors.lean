import SandwichGrid
import JointAux

noncomputable section
namespace JointGrid
open RegularBridge WindowBridge Matrix QuantumCommon QCert Real BlockDiagMemory ConsumerResolvent
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1900000

variable {I U : Type} [Fintype I] [DecidableEq I] [Fintype U]

omit [Fintype I] in
theorem eval_definite {P : U → Sq I} {x : U → ℝ} (hp : ∀ i, 0 ≤ P i)
    (pt : ∑ i, P i = 1) (hx : ∀ i, 0 < x i) : (binEval P x).PosDef := by
  obtain ⟨b,hb⟩ := (Set.finite_range (fun i => log (x i))).bddBelow
  have le (i : U) : exp b ≤ x i :=
    (exp_le_exp.mpr (hb (Set.mem_range_self i))).trans_eq (exp_log (hx i))
  have e : binEval P x = exp b • (1:Sq I) + binEval P (fun i => x i - exp b) := by
    simp only [binEval,sub_smul,Finset.sum_sub_distrib,← Finset.smul_sum,pt,add_sub_cancel]
  rw [e]
  exact (Matrix.PosDef.one.smul (exp_pos b)).add_posSemidef
    (Matrix.posSemidef_sum _ fun i _ => (hp i).posSemidef.smul (sub_nonneg.mpr (le i)))

theorem chart_definite {Z : Fin 2 → Sq I} (u : WordFixed.Charts Z)
    (hz : ∀ i, IsQuantumState (Z i)) (i : Fin 2) (s : ℝ) :
    (u.form i s).PosDef := by
  obtain ⟨L,hL⟩ := WordFixed.single_floor (hz i)
  obtain ⟨M,fm,v,E,a,b,_⟩ := u.spectrum hz i hL
  rw [u.form_eq hz i a]
  exact eval_definite (effect_pos a (u.J i)) (effect_sum b (u.j_iso i)) (fun _ => exp_pos _)

theorem label_definite {T : Sq I} (hp : T.PosDef) {s : ℝ} (ne : s ≠ 0) :
    ∃ M : Sq I, M.PosDef ∧ massPower M (-s/2) = CFC.sqrt T := by
  obtain ⟨A,v,p,hv,e⟩ := mass_spectrum hp
  have ap (i : I) := (atAngle_proj_pos (p.herm i) (p.idem i)).nonneg
  let d (i : I) := v i ^ (-1/s)
  have hd (i : I) : 0 < d i := rpow_pos_of_pos (hv i) _
  refine ⟨binEval A d,eval_definite ap p.total hd,?_⟩
  rw [mass_power p hd]
  let f (i : I) := d i ^ (-s/2)
  have pf := eval_definite (x := f) ap p.total (fun i => rpow_pos_of_pos (hd i) _)
  have eq : (binEval A f)^2 = T := by
    rw [sq,spectral_mul p,← e]
    congr 1
    funext i
    unfold f d
    rw [← rpow_add (hd i),← rpow_mul (hv i).le,
      show (-1/s)*(-s/2 + -s/2) = 1 by field_simp; ring,rpow_one]
  rw [← eq,CFC.sqrt_sq _ pf.posSemidef.nonneg]

theorem chart_label {Z : Fin 2 → Sq I} (u : WordFixed.Charts Z)
    (hz : ∀ i, IsQuantumState (Z i)) (i : Fin 2) {s : ℝ} (ne : s ≠ 0) :
    ∃ M : Sq u.F, M.PosDef ∧ massPower M (-s/2) = CFC.sqrt (u.form i s) :=
  label_definite (chart_definite u hz i s) ne

end JointGrid
#print axioms JointGrid.eval_definite
#print axioms JointGrid.chart_definite
#print axioms JointGrid.label_definite
#print axioms JointGrid.chart_label
