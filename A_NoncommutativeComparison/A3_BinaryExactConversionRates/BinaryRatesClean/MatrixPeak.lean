import PeakModel

noncomputable section
namespace PeakForms
open JointGrid SingleSign CongruentForms RegularBridge WindowBridge Matrix QuantumCommon QCert Real
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {L : Type} {D : ℝ} {M : ∀ X : Packet L, Sq X.D} {X : Packet L}

def traceValue (M : ∀ X : Packet L, Sq X.D) (D : ℝ) (X : Packet L) : ℝ :=
  (massPower (M X) D).trace.re

def topValue (M : ∀ X : Packet L, Sq X.D) (D : ℝ) (X : Packet L) : ℝ := by
  classical
  exact if hn : Nonempty X.D then
    if h : (M X).PosSemidef then peak (unit_spectrum h).choose_spec.choose ^ D else 0
  else 0

theorem traceValue_eval {P : X.D → Sq X.D} {x : X.D → ℝ}
    (p : ProjectionFamily P) (t : ∀ i, (P i).trace.re = 1)
    (hx : ∀ i, 0 ≤ x i) (e : binEval P x = M X) (D : ℝ) :
    traceValue M D X = ∑ i, x i ^ D := by
  rw [traceValue,← e,mass_eval p hx,eval_unit_trace t]

theorem peak_eval_le {I : Type} [Fintype I] [Nonempty I] {x y : I → ℝ}
    (h : ∀ f : ℝ → ℝ, (∑ i, f (x i)) = ∑ i, f (y i)) : peak x ≤ peak y := by
  apply peak_le
  intro i
  have e := h (fun z => max (z - peak y) 0)
  have eq (j : I) : max (y j - peak y) 0 = 0 :=
    max_eq_right (sub_nonpos.mpr (le_peak y j))
  simp only [eq,Finset.sum_const_zero] at e
  exact sub_nonpos.mp ((le_max_left _ (0:ℝ)).trans
    ((Finset.single_le_sum (f := fun j => max (x j - peak y) 0)
      (fun _ _ => le_max_right _ _) (Finset.mem_univ i)).trans_eq e))

theorem topValue_eval [Nonempty X.D] {P : X.D → Sq X.D} {x : X.D → ℝ}
    (p : ProjectionFamily P) (t : ∀ i, (P i).trace.re = 1)
    (hx : ∀ i, 0 ≤ x i) (e : binEval P x = M X) (D : ℝ) :
    topValue M D X = peak x ^ D := by
  have h : (M X).PosSemidef := by
    rw [← e]
    exact Matrix.posSemidef_sum _ fun i _ =>
      (atAngle_proj_pos (p.herm i) (p.idem i)).smul (hx i)
  rw [topValue,dite_eq_left ‹Nonempty X.D›,dite_eq_left h]
  let Q := (unit_spectrum h).choose
  let y := (unit_spectrum h).choose_spec.choose
  obtain ⟨q,tq,_,eq⟩ := (unit_spectrum h).choose_spec.choose_spec
  have inter : (1:Sq X.D) * binEval P x = binEval Q y * 1 := by
    rw [Matrix.one_mul,Matrix.mul_one,e]
    exact eq.symm
  have test (f : ℝ → ℝ) : (∑ i, f (x i)) = ∑ i, f (y i) := by
    have r := eval_intertwine q p inter f
    rw [Matrix.one_mul,Matrix.mul_one] at r
    rw [← eval_unit_trace t (fun i => f (x i)),r,eval_unit_trace tq]
  exact congrArg (fun z : ℝ => z ^ D)
    (le_antisymm (peak_eval_le (fun f => (test f).symm)) (peak_eval_le test))

theorem top_power (hp : ∀ X, (M X).PosSemidef) (hd : 0 < D) (X : Packet L) :
    topValue M D X = (topValue M 1 X)^D := by
  rcases isEmpty_or_nonempty X.D with he|hn
  · have z : ¬ Nonempty X.D := not_nonempty_iff.mpr he
    simp only [topValue,dite_eq_right z,Real.zero_rpow hd.ne']
  obtain ⟨P,x,p,t,hx,e⟩ := unit_spectrum (hp X)
  rw [topValue_eval p t hx e,topValue_eval p t hx e,Real.rpow_one]

theorem top_nonneg (hp : ∀ X, (M X).PosSemidef) (_hd : 0 < D) (X : Packet L) :
    0 ≤ topValue M D X := by
  rcases isEmpty_or_nonempty X.D with he|hn
  · have z : ¬ Nonempty X.D := not_nonempty_iff.mpr he
    rw [topValue,dite_eq_right z]
  obtain ⟨P,x,p,t,hx,e⟩ := unit_spectrum (hp X)
  obtain ⟨i,hi⟩ := peak_attained x
  rw [topValue_eval p t hx e,hi]
  exact rpow_nonneg (hx i) _

theorem matrix_peak (hd : 0 < D) (h : EvalLaw D (traceValue M D))
    (hp : ∀ X, (M X).PosSemidef) : PeakModel D (traceValue M D) (topValue M D) := by
  have bounds (X : Packet L) : 0 ≤ topValue M D X ∧ topValue M D X ≤ traceValue M D X ∧
      traceValue M D X ≤ (Fintype.card X.D : ℝ) * topValue M D X := by
    rcases isEmpty_or_nonempty X.D with he|hn
    · have z : ¬ Nonempty X.D := not_nonempty_iff.mpr he
      rw [h.empty X,topValue,dite_eq_right z,mul_zero]
      exact ⟨le_rfl,le_rfl,le_rfl⟩
    obtain ⟨P,x,p,t,hx,e⟩ := unit_spectrum (hp X)
    rw [traceValue_eval p t hx e,topValue_eval p t hx e]
    obtain ⟨i,hi⟩ := peak_attained x
    have nn : 0 ≤ peak x := (hx i).trans_eq hi.symm
    refine ⟨rpow_nonneg nn _,?_,?_⟩
    · rw [hi]
      exact Finset.single_le_sum (f := fun j => x j ^ D) (fun j _ => rpow_nonneg (hx j) _)
        (Finset.mem_univ i)
    · simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
        (Finset.sum_le_sum (s := Finset.univ) fun j _ => rpow_le_rpow (hx j) (le_peak x j) hd.le)
  exact ⟨h, fun X => (bounds X).1, fun X => (bounds X).2.1, fun X => (bounds X).2.2⟩

end PeakForms
#print axioms PeakForms.traceValue
#print axioms PeakForms.topValue
#print axioms PeakForms.traceValue_eval
#print axioms PeakForms.peak_eval_le
#print axioms PeakForms.topValue_eval
#print axioms PeakForms.top_power
#print axioms PeakForms.top_nonneg
#print axioms PeakForms.matrix_peak
