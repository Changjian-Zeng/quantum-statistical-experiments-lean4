import PeakAmplification
import PacketWeights
noncomputable section
namespace OrderFamily
open Matrix QuantumCommon QCert BlockDiagMemory Real Filter Topology
open JointGrid CongruentForms SingleSign RegularBridge ArcFamily ExteriorPowers
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1500000
open PacketSystems WindowBridge
variable {L : Type} {P Q R : Input L}

abbrev flat (L : Type) {a : ℝ} (ha : 0 < a) := state (weight L a ha)

theorem flat_mono {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (h : a ≤ d) :
    lower (flat L ha) (flat L hd) := by
  refine ⟨CPTPMap.id Unit,fun i => ?_⟩
  change ((CPTPMap.id Unit).apply (a • (1 : Sq Unit))).PosDef ∧
    (CPTPMap.id Unit).apply (a • (1 : Sq Unit)) ≤ d • (1 : Sq Unit)
  rw [CPTPMap.id_apply]
  exact ⟨PosDef.one.smul ha,smul_le_smul_of_nonneg_right h PosSemidef.one.nonneg⟩

theorem flat_pow {a : ℝ} (ha : 0 < a) (n : ℕ) :
    flat L (pow_pos ha n) = (flat L ha) ^ n := by
  induction n with
  | zero => simp only [pow_zero,flat,weight_one]
  | succ n ih =>
    rw [pow_succ (flat L ha),← ih]
    unfold flat
    simp only [pow_succ]
    exact scalar_mul L (pow_pos ha n) ha

def uniformRow (L : Type) (I : Type) [Fintype I] [DecidableEq I] (hi : Nonempty I)
    {a : ℝ} (ha : 0 < a) : Input L :=
  ⟨packetOf (fun _ => a • (1 : Sq I)) (fun _ => PosDef.one.smul ha), hi⟩

theorem uniform_value (I : Type) [Fintype I] [DecidableEq I] (hi : Nonempty I)
    {a : ℝ} (ha : 0 < a) :
    state (uniformRow L I hi ha) =
      flat L (mul_pos ha (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hi))) := by
  let p := a * (Fintype.card I : ℝ)
  have hp : 0 < p := mul_pos ha (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hi))
  have t : (a • (1 : Sq I)).trace = (p : ℂ) := by
    simp [p,Matrix.trace_smul,Complex.real_smul]
  apply state_eq.mpr
  exact ⟨fixed_matrix_change hp (weight_trace p) t (PosDef.one.smul ha).posSemidef,
    fixed_matrix_change hp t (weight_trace p) (PosDef.one.smul hp).posSemidef⟩

theorem row_bound [Fintype L] {I : Type} [Fintype I] [DecidableEq I]
    {A B : L → Sq I} (h : ∀ i, (A i).PosDef) (g : ∀ i, (B i).PosDef) :
    ∃ a : ℝ, 0 < a ∧ ∀ i, A i ≤ a • B i := by
  obtain ⟨m,e⟩ := Finite.bddAbove_range (fun i => ((B i)⁻¹ * A i).trace.re)
  refine ⟨max 1 m,one_pos.trans_le (le_max_left _ _),fun i => ?_⟩
  exact (RayForms.trace_dominate (h i).posSemidef (g i)).2.trans
    (smul_le_smul_of_nonneg_right ((e ⟨i,rfl⟩).trans (le_max_right _ _)) (g i).posSemidef.nonneg)

theorem flat_sandwich [Fintype L] (x : System L) :
    (∃ a : ℝ, ∃ ha : 0 < a, lower (flat L ha) x) ∧
    (∃ d : ℝ, ∃ hd : 0 < d, lower x (flat L hd)) := by
  obtain ⟨X,rfl⟩ := state_surj L x
  let I := X.val.D
  let B : L → Sq I := fun _ => 1
  have h : ∀ i, (B i).PosDef := fun _ => PosDef.one
  obtain ⟨a,ha,e⟩ := row_bound h X.val.hp
  obtain ⟨d,hd,g⟩ := row_bound X.val.hp h
  have k : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr X.property)
  constructor
  · refine ⟨_,mul_pos (inv_pos.mpr ha) k,?_⟩
    rw [← uniform_value I X.property (inv_pos.mpr ha)]
    refine ⟨CPTPMap.id I,fun i => ?_⟩
    change ((CPTPMap.id I).apply (a⁻¹ • (1 : Sq I))).PosDef ∧
      (CPTPMap.id I).apply (a⁻¹ • (1 : Sq I)) ≤ X.val.val i
    rw [CPTPMap.id_apply]
    refine ⟨PosDef.one.smul (inv_pos.mpr ha),?_⟩
    have z := smul_le_smul_of_nonneg_left (e i) (inv_pos.mpr ha).le
    rw [smul_smul,inv_mul_cancel₀ ha.ne',one_smul] at z
    exact z
  refine ⟨_,mul_pos hd k,?_⟩
  rw [← uniform_value I X.property hd]
  refine ⟨CPTPMap.id I,fun i => ?_⟩
  change ((CPTPMap.id I).apply (X.val.val i)).PosDef ∧
    (CPTPMap.id I).apply (X.val.val i) ≤ d • (1 : Sq I)
  rw [CPTPMap.id_apply]
  exact ⟨X.val.hp i,g i⟩

end OrderFamily
