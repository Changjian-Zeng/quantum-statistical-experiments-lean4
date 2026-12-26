import PairPinAlgebra
import QuantumCommon.SpanConst

noncomputable section
namespace PinnedRates.Faithful
open JointGrid (Packet)
open Matrix QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1900000

def labelRow (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : Packet (Fin 2) where
  D := Unit
  val i := (if i = 0 then a else b) • (1:Sq Unit)
  hp i := Matrix.PosDef.one.smul (by split <;> assumption)

def label (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : Space := tag (labelRow a b ha hb)

theorem label_zero (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : mass 0 (label a b ha hb) = a := by
  change (a • (1:Sq Unit)).trace.re = a
  simp [Matrix.trace,Complex.real_smul]

theorem label_one (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : mass 1 (label a b ha hb) = b := by
  change (b • (1:Sq Unit)).trace.re = b
  simp [Matrix.trace,Complex.real_smul]

variable {a b c d : ℝ} {ha : 0 < a} {hb : 0 < b} {hc : 0 < c} {hd : 0 < d}

theorem label_mul (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    label a b ha hb * label c d hc hd =
      label (a*c) (b*d) (mul_pos ha hc) (mul_pos hb hd) := by
  apply tag_eq.mpr
  apply pair_reindex (Equiv.punitProd Unit)
  intro i
  have e (u v : ℝ) := scalar_action u (v • (1:Sq Unit))
  fin_cases i
  · have z := e a c
    rw [smul_smul] at z
    exact z
  · have z := e b d
    rw [smul_smul] at z
    exact z

theorem label_scale (ha : 0 < a) (hb : 0 < b) {k : ℝ≥0} (hk : 0 < k) :
    k • label a b ha hb =
      label (k*a) (k*b) (mul_pos (NNReal.coe_pos.mpr hk) ha) (mul_pos (NNReal.coe_pos.mpr hk) hb) := by
  unfold label
  rw [smul_tag hk]
  apply tag_eq.mpr
  apply pair_reindex (Equiv.refl Unit)
  intro i
  fin_cases i
  · exact (smul_smul (k:ℝ) a (1:Sq Unit)).symm
  · exact (smul_smul (k:ℝ) b (1:Sq Unit)).symm

theorem label_unit : label 1 1 one_pos one_pos = 1 := by
  apply tag_eq.mpr
  apply pair_reindex (Equiv.refl Unit)
  intro i
  exact (one_smul ℝ (1:Sq Unit)).symm.trans (by fin_cases i <;> rfl)

theorem label_diag {k : ℝ≥0} (hk : 0 < k) :
    label k k (NNReal.coe_pos.mpr hk) (NNReal.coe_pos.mpr hk) = k • (1:Space) := by
  rw [← label_unit,label_scale _ _ hk]
  congr 1 <;> exact (mul_one _).symm

theorem label_add (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (e : a*d = b*c) :
    label a b ha hb + label c d hc hd =
      label (a+c) (b+d) (add_pos ha hc) (add_pos hb hd) := by
  let k : ℝ≥0 := ⟨c/a,(div_pos hc ha).le⟩
  have hk : 0 < k := NNReal.coe_pos.mp (div_pos hc ha)
  have m : (k:ℝ) * a = c := div_mul_cancel₀ _ ha.ne'
  have n : (k:ℝ) * b = d := by
    change c / a * b = _
    field_simp
    nlinarith
  have u : k • label a b ha hb = label c d hc hd := by
    rw [label_scale ha hb hk]
    congr 1
  have e1 := add_smul (1:ℝ≥0) k (label a b ha hb)
  rw [one_smul] at e1
  rw [← u, ← e1, label_scale ha hb (add_pos one_pos hk)]
  congr 1 <;> simp [add_mul,m,n]

theorem row_real {I : Type} [Fintype I] {A : Sq I} (p : A.PosSemidef) :
    A.trace = (A.trace.re : ℂ) := Complex.ext rfl (Complex.nonneg_iff.mp p.trace_nonneg).2.symm

theorem forget (x : Space) (ne : x ≠ 0) :
    Rel x (label _ _ (mass_pos 0 ne) (mass_pos 1 ne)) := by
  obtain ⟨X,rfl⟩ := tag_surj x
  obtain ⟨Φ,f⟩ := constant_state_channel X.D (1:Sq Unit) ⟨Matrix.PosSemidef.one,by simp⟩
  apply rel_tag.mpr
  refine ⟨Φ,fun i => ?_⟩
  refine (f _).trans ?_
  rw [row_real (X.hp i).posSemidef, Complex.coe_smul]
  fin_cases i <;> rfl

theorem forget_unit {x : Space} (n : N x) : Rel x 1 := by
  have ne : x ≠ 0 := by
    intro e
    have a := n 0
    rw [e,map_zero] at a
    exact zero_ne_one a
  have h := forget x ne
  simpa only [n 0,n 1,label_unit] using h

theorem label_merge (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    Rel (label a b ha hb + label c d hc hd) (label (a+c) (b+d) (add_pos ha hc) (add_pos hb hd)) := by
  apply rel_tag.mpr
  refine ⟨JointLift.foldChannel Unit,fun i => ?_⟩
  have e (u v : ℝ) : (JointLift.foldChannel Unit).apply
      (fromBlocks (u • (1:Sq Unit)) 0 0 (v • (1:Sq Unit))) = (u+v) • (1:Sq Unit) := by
    rw [JointLift.fold_apply,add_smul]
    rfl
  fin_cases i
  · exact e a c
  · exact e b d

end PinnedRates.Faithful
#print axioms PinnedRates.Faithful.label_merge
#print axioms PinnedRates.Faithful.labelRow
#print axioms PinnedRates.Faithful.label
#print axioms PinnedRates.Faithful.label_zero
#print axioms PinnedRates.Faithful.label_one
#print axioms PinnedRates.Faithful.label_mul
#print axioms PinnedRates.Faithful.label_scale
#print axioms PinnedRates.Faithful.label_diag
#print axioms PinnedRates.Faithful.label_unit
#print axioms PinnedRates.Faithful.label_add
#print axioms PinnedRates.Faithful.row_real
#print axioms PinnedRates.Faithful.forget
#print axioms PinnedRates.Faithful.forget_unit