import PinOrdContract

noncomputable section
namespace PinOrd
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge Real Filter Topology
open JointGrid SingleSign CongruentForms
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1600000

open JointLift
variable {L D : Type} [Fintype D] [DecidableEq D] {w : L → ℝ} {f : Packet L → ℝ}

theorem expand_axis {b : L} (r : ClosedReading w f)
    (hb : w b < 0) (hs : ∀ i, i ≠ b → 0 < w i) :
    Expanding (fun P => f (factors b P)) := by
  intro E fe de A B ha hB K hk e
  obtain ⟨U,hu,hn,hc⟩ := expand_gram b ha hB K hk e
  let Φ : CPTPMap E E := {
    krausLen := 1
    kraus := fun _ => U
    trace_preserving := by rw [Fintype.sum_unique,hu] }
  refine r.mono ⟨Φ,fun i => ?_⟩
  change Step Φ (formAt b A i) (formAt b B i) (w i)
  constructor
  · intro eq
    have hi : i ≠ b := fun k => (hb.trans zero_lt_one).ne (k ▸ eq)
    have e := (positive_change (show IsUnit U from ⟨⟨U,Uᴴ,mul_eq_one_comm.mp hu,hu⟩,rfl⟩) (form_pos b ha i)
      (form_pos b hB i)).mp (hc i hi)
    change (∑ _ : Fin 1, U * associated (formAt b A i) * Uᴴ) ≤ associated (formAt b B i)
    rw [Fintype.sum_unique]
    exact e.symm.le
  intro hi
  refine (test_iff hi).mpr ?_
  intro I fi di T ht
  have act : (amp I Φ).apply T = ((1:Sq I) ⊗ₖ U) * T * ((1:Sq I) ⊗ₖ U)ᴴ := by
    rw [amp_sum]
    change (∑ _ : Fin 1, ((1:Sq I) ⊗ₖ U) * T * ((1:Sq I) ⊗ₖ U)ᴴ) = _
    rw [Fintype.sum_unique]
  rw [act,branch_weight]
  by_cases ne : i = b
  · subst i
    exact ⟨fun h => (hb.not_ge h.le).elim,fun _ => statistic_le_gram hn hi ht⟩
  exact ⟨fun _ => statistic_le_gram (hc i ne).le hi ht,
    fun h => ((hs i ne).not_ge h.le).elim⟩

variable [Fintype L] [DecidableEq L] {b : L} {X Y : L → Sq D}

theorem neg_mono (hw : ClosedPowers w) (r : ClosedReading w f)
    (hb : w b < 0) (hp : 0 < coeff w f b) (hs : ∀ i, i ≠ b → 0 < w i)
    (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef) (le : ∀ i, X i ≤ Y i) :
    f (factors b (packetOf X hx)) ≤ f (factors b (packetOf Y hy)) := by
  let Z := fun i => if i = b then Y b else X i
  have hz (i : L) : (Z i).PosDef := by
    by_cases e : i = b
    · simpa only [Z,ite_eq_left e] using hy b
    · simpa only [Z,ite_eq_right e] using hx i
  have z : Z b = Y b := ite_eq_left rfl
  have off (i : L) (h : i ≠ b) : X i = Z i := (ite_eq_right h).symm
  obtain ⟨ku,k,h⟩ := form_change b hx hz off ((le b).trans_eq z.symm)
  have a := contract_axis hw r hb hp hs (form_pos b hx) (form_pos b hz)
    k (h b).symm.le (fun i _ => (h i).le)
    (fun i _ => ((positive_change ku (form_pos b hx i) (form_pos b hz i)).mp (h i)).symm.le)
  have dec := form_decrease b hz hy z (fun i e => (off i e).symm.trans_le (le i))
  have id : (1:Sq D)ᴴ*1 ≤ 1 := by simp
  have base := form_same b hz hy z
  have c := contract_axis hw r hb hp hs (form_pos b hz) (form_pos b hy)
    id (by rw [Matrix.mul_one,base]) (fun i _ => by rw [Matrix.mul_one]; exact dec i)
    (fun i _ => by
      rw [Matrix.one_mul,conjTranspose_one,Matrix.mul_one]
      exact form_inv_le (plus_gram_pos (form_pos b hy i)) (plus_gram_pos (form_pos b hz i)) (dec i))
  exact a.trans c

omit [Fintype L] in
theorem neg_line (hw : ClosedPowers w) (b : L) (x : L → ℝ) :
    factors b (scalarInput x) = lineTest w (minusLog b w x) := by
  let A : L → Sq Unit := fun i => exp (x i) • (1:Sq Unit)
  have e : formAt b A = fun i => exp (-w i * minusLog b w x i / 2) • (1:Sq Unit) := by
    funext i
    by_cases h : i = b
    · subst i
      rw [form_at_base,minusLog,ite_eq_left rfl,neg_mul,mul_div_cancel₀ _ (hw b).2.2,neg_neg]
      exact root_line _
    rw [form_at_other b _ h,minusLog,ite_eq_right h,neg_mul,mul_div_cancel₀ _ (hw i).2.2]
    dsimp only [A]
    rw [root_line,inv_line,smul_mul_assoc,Matrix.one_mul,smul_smul,smul_mul_assoc,
      Matrix.one_mul,smul_smul,← exp_add,← exp_add,root_line]
    congr 2
    ring
  unfold factors lineTest shiftBy
  congr 1

theorem neg_value (hw : ClosedPowers w) (r : ClosedReading w f) (b : L) (x : L → ℝ) :
    f (factors b (scalarInput x)) = exp (∑ i, x i * negCoeff b w (coeff w f) i) := by
  rw [neg_line hw, axis_formula r]
  congr 1
  let p := coeff w f
  have e : ∑ i ∈ Finset.univ.erase b, minusLog b w x i * p i =
      ∑ i ∈ Finset.univ.erase b, (x i - x b) * (p i / w i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [minusLog,ite_eq_right (Finset.ne_of_mem_erase hi)]
    ring
  have n := neg_identity b w p x
  rw [← Finset.sum_erase_add _ (fun i => (x i - x b) * (p i / w i)) (Finset.mem_univ b)] at n
  change ∑ i, minusLog b w x i * p i = ∑ i, x i * negCoeff b w p i
  rw [← Finset.sum_erase_add _ (fun i => minusLog b w x i * p i) (Finset.mem_univ b),
    e,minusLog,ite_eq_left rfl]
  linear_combination n

end PinOrd
#print axioms PinOrd.expand_axis
#print axioms PinOrd.neg_mono
#print axioms PinOrd.neg_line
#print axioms PinOrd.neg_value
