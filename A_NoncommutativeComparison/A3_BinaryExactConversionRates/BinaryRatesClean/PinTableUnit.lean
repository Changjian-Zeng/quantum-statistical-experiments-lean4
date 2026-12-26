import PinTableOrder

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge Real Filter
open JointGrid (Packet Full OpenPowers)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1800000

variable {L : Type} {w : L → ℝ} {X Y Z T : Packet (Option L)}

theorem weighted_zero (hw : OpenPowers w) :
    let _ := packetRing hw
    ∀ x : Space w, Weighted w 0 x := by
  intro inst x
  obtain ⟨X,rfl⟩ := tag_surj w x
  let V := Packet.zero (Option L)
  let _ : IsEmpty V.D := inferInstanceAs (IsEmpty Empty)
  obtain ⟨Φ,h⟩ := JointGrid.empty_across w (fun i => V.val (some i))
    (fun i => X.val (some i))
  refine (weighted_tag (X := V) (Y := X)).mpr ⟨Φ,?_,h⟩
  have e : V.val none = 0 := Subsingleton.elim _ _
  have z := Φ.apply_sub (V.val none) (V.val none)
  rw [sub_self,sub_self] at z
  rw [e,z]
  exact (X.hp none).posSemidef.nonneg

theorem weighted_finite (hw : OpenPowers w) :
    let _ := packetRing hw
    ∀ x : Space w, ¬ Weighted w (1+x) x := by
  intro inst x h
  have mono : ∀ x y : Space w, Weighted w x y → μ hw x ≤ μ hw y := by
    intro a b t
    obtain ⟨X,rfl⟩ := tag_surj w a
    obtain ⟨Y,rfl⟩ := tag_surj w b
    exact (weighted_tag.mp t).mass
  have p := mono _ _ h
  rw [map_add,map_one] at p
  linarith

theorem weighted_line (hw : OpenPowers w) :
    let _ := packetRing hw
    let _ := packetAlgebra hw
    ∀ {a b : ℝ} {c : ℝ≥0}, 1 ≤ c → a ≤ log c + b →
      Weighted w (shift w a) (c • shift w b) := by
  intro inst alg a b c hc h
  have pc := zero_lt_one.trans_le hc
  unfold shift
  rw [smul_tag hw pc]
  apply weighted_trans (weighted_of_below (below_tag.mpr (shift_mono hw h)))
  apply weighted_tag.mpr
  refine ⟨CPTPMap.id Unit,?_,?_⟩
  · change (CPTPMap.id Unit).apply (1:Sq Unit) ≤ (c:ℝ) • (1:Sq Unit)
    rw [CPTPMap.id_apply]
    exact le_smul_of_one_le_left (by exact Matrix.PosSemidef.one.nonneg) (by exact_mod_cast hc)
  · intro i
    change Full _ (exp (-w i * (log c + b) / 2) • (1:Sq Unit))
      (exp (-w i * log c / 2) • exp (-w i * b / 2) • (1:Sq Unit)) _ _
    rw [smul_smul,← exp_add,show -w i * log c / 2 + -w i * b / 2 = -w i * (log c + b) / 2 by ring]
    exact JointGrid.full_self _ _

theorem weighted_smul (hw : OpenPowers w) :
    let _ := packetRing hw
    let _ := packetAlgebra hw
    ∀ {x y : Space w}, Weighted w x y → ∀ c : ℝ≥0, Weighted w (c • x) (c • y) := by
  intro inst alg x y h c
  rw [Algebra.smul_def,Algebra.smul_def]
  obtain ⟨X,rfl⟩ := tag_surj w x
  obtain ⟨Y,rfl⟩ := tag_surj w y
  obtain ⟨Z,e⟩ := tag_surj w (algebraMap ℝ≥0 (Space w) c)
  rw [← e]
  exact (weighted_tag.mp h).left hw Z

theorem weighted_bounds [Finite L] (hw : OpenPowers w) :
    let _ := packetRing hw
    let _ := packetAlgebra hw
    ∀ x : Space w, x ≠ 0 →
      (∃ t : ℝ≥0, Weighted w x (t • (1:Space w))) ∧
      (∃ t : ℝ≥0, Weighted w (1:Space w) (t • x)) := by
  intro inst alg x hx
  let m : ℝ≥0 := ⟨μ hw x,(μ_pos hw hx).le⟩
  have hp : 0 < m := μ_pos hw hx
  obtain ⟨X,h⟩ := tag_surj w (m⁻¹ • x)
  have e : (X.val none).trace.re = 1 := by
    rw [← μ_tag hw,h,μ_scale hw,NNReal.coe_inv]
    exact inv_mul_cancel₀ (μ_pos hw hx).ne'
  obtain ⟨a,b,lo,hi⟩ := pinned_box_re hw X e
  have z : shift w 0 = 1 := tag_eq.mpr (shift_zero hw)
  let r (t : ℝ) : ℝ≥0 := ⟨exp (max t 0),(exp_pos _).le⟩
  have hr (t : ℝ) : 1 ≤ r t :=
    show (1:ℝ) ≤ exp (max t 0) from one_le_exp (le_max_right _ _)
  have lr (t : ℝ) : t ≤ log (r t) := by
    change t ≤ log (exp _)
    rw [log_exp]
    exact le_max_left _ _
  constructor
  · have v := weighted_trans (weighted_of_below (below_tag.mpr hi))
      (weighted_line hw (hr b) (show b ≤ log (r b) + 0 by simpa using lr b))
    have j := weighted_smul hw v m
    rw [h,smul_inv_smul₀ hp.ne',z,smul_smul] at j
    exact ⟨_,j⟩
  · have j := weighted_trans (weighted_line hw (hr (-a))
        (show (0:ℝ) ≤ log (r (-a)) + a by linarith only [lr (-a)]))
      (weighted_of_below (below_smul hw (below_tag.mpr lo) _))
    rw [z,h,smul_smul] at j
    exact ⟨_,j⟩

theorem weighted_order [Finite L] (hw : OpenPowers w) :
    let _ := packetRing hw
    let _ := packetAlgebra hw
    JointGrid.Compatible (Weighted w) := by
  intro inst alg
  refine ⟨fun x => weighted_of_below ((order_rules hw).1 x),weighted_trans,?_,?_,
    weighted_zero hw,weighted_finite hw,?_,fun x hx => (weighted_bounds hw x hx).2⟩
  · intro x y u v p q
    obtain ⟨X,rfl⟩ := tag_surj w x
    obtain ⟨Y,rfl⟩ := tag_surj w y
    obtain ⟨U,rfl⟩ := tag_surj w u
    obtain ⟨V,rfl⟩ := tag_surj w v
    exact (weighted_tag.mp p).sum hw (weighted_tag.mp q)
  · intro x y h z
    rw [mul_comm x,mul_comm y]
    obtain ⟨X,rfl⟩ := tag_surj w x
    obtain ⟨Y,rfl⟩ := tag_surj w y
    obtain ⟨Z,rfl⟩ := tag_surj w z
    exact (weighted_tag.mp h).left hw Z
  · intro x
    rcases eq_or_ne x 0 with rfl|h
    · exact ⟨1,weighted_zero hw _⟩
    exact (weighted_bounds hw x h).1

end PinnedRates
#print axioms PinnedRates.weighted_zero
#print axioms PinnedRates.weighted_finite
#print axioms PinnedRates.weighted_line
#print axioms PinnedRates.weighted_smul
#print axioms PinnedRates.weighted_bounds
#print axioms PinnedRates.weighted_order
