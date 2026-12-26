import LiftDefs

noncomputable section
namespace AnchorLift
open Matrix QuantumCommon QCert BlockDiagMemory WordFixed RegularBridge WindowBridge
open Real ConsumerResolvent
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 4000000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n : ℕ}

theorem normal_square {M : Sq I} (h : M.PosDef) :
    massPower M (-1/2) * massPower M (-1/2) = massPower M (-1) := by
  obtain ⟨A,m,p,hm,e⟩ := mass_spectrum h
  rw [← e,mass_power p hm,mass_power p hm,spectral_mul p]
  have k (i : I) : m i ^ ((-1:ℝ)/2) * m i ^ ((-1:ℝ)/2) = m i ^ (-1:ℝ) := by
    rw [← rpow_add (hm i),show (-1:ℝ)/2+-1/2 = -1 by ring]
  simp only [k]

theorem column_return {E : Type} [Fintype E] {W : E → Matrix I G ℂ} (h : LeftData W)
    {X : Sq I} {A : Sq G} (mx : X ∈ leftSpace W) (ma : Xᴴ ∈ leftSpace W)
    (e : ∀ j, W j * A = weightedForm (colMass W) (-1) X * W j) :
    (kraus_channel W h.gram).apply A = Xᴴ * X ∧
    (columnShrink W h.hp).apply (Xᴴ * X) = A := by
  let T := massPower (colMass W) (-1/2)
  have th : Tᴴ = T := (mass_herm h.hp _).eq
  have comm := left_commute h.gram (left_mul ma mx) (by
    rw [conjTranspose_mul,conjTranspose_conjTranspose]
    exact left_mul ma mx)
  have tc : T * (Xᴴ * X) = Xᴴ * X * T := RegularBridge.mass_commute h.hp comm _
  have act (j : E) : W j * A = (T * (Xᴴ * X) * T) * W j := by
    rw [e,weight_factor h mx ma,Matrix.mul_assoc T,← tc,← Matrix.mul_assoc T,
      show T * T = massPower (colMass W) (-1) from normal_square h.hp]
  constructor
  · rw [kraus_channel_apply]
    simpa only [T,RegularBridge.colMass,act,Matrix.mul_assoc,← Matrix.mul_sum] using
      compress_recover (mass_normal h.hp) tc
  · unfold columnShrink
    rw [kraus_channel_apply]
    change (∑ j, ((W j)ᴴ * T) * (Xᴴ * X) * ((W j)ᴴ * T)ᴴ) = A
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,th,Matrix.mul_assoc] using
      left_unique h.gram act

theorem form_base (hz : ∀ i, IsQuantumState (Z i)) (u : Charts Z) :
    u.form 0 (-1) = baseState u := by
  obtain ⟨U, fu, x, P, p⟩ := atAngle_spectrum (hz 0).1
  have a : atAnglePower (Z 0) (-2 * -1) = Z 0 := by
    rw [p.power (hz 0).1]
    simpa only [atAngleEval, show (-2 : ℝ) * -1 / 2 = 1 by norm_num, Real.rpow_one] using p.expand
  rw [u.form_restore hz,a]
  rfl

theorem anchor_columns (hz : ∀ i, IsQuantumState (Z i)) (u : Charts Z)
    (w : Charts (WordFixed.compressed Z n)) :
    (kraus_channel (u.columns w) (u.ready hz w).gram).apply (baseState w) =
      tensorPowerMat (baseState u) n ∧
    (columnShrink (u.columns w) (u.ready hz w).hp).apply (tensorPowerMat (baseState u) n) =
      baseState w := by
  obtain ⟨mx,ma,act⟩ := u.root_data hz w 0 (-1)
  have root : (u.root n 0 (-1))ᴴ * u.root n 0 (-1) = tensorPowerMat (baseState u) n := by
    rw [u.root_gram hz,← form_base hz u]
    unfold fcBlock
    rw [atAngle_power_tensor (hz 0).1, u.form_restore hz 0 (-1), rect_star]
    change rect u.Hᴴ n * rect _ n * rect u.H n = _
    rw [rect_mul,rect_mul]
    rfl
  have e := column_return (u.ready hz w) mx ma act
  rw [root,form_base ((word_exact Z n).2.2 hz) w] at e
  exact e

theorem direct_anchor (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : Charts Z) (v : Charts Y) (w : Charts (WordFixed.compressed Z n))
    (y : Charts (WordFixed.compressed Y n)) {Γ : CPTPMap (Fin n → u.F) (Fin n → v.F)}
    (e : Γ.apply (tensorPowerMat (baseState u) n) = tensorPowerMat (baseState v) n) :
    (direct_map (u.ready hz w) Γ (v.ready hy y)).apply (baseState w) = baseState y := by
  rw [direct_map,CPTPMap.comp_apply,CPTPMap.comp_apply,(anchor_columns hz u w).1,
    e,(anchor_columns hy v y).2]

end AnchorLift
#print axioms AnchorLift.normal_square
#print axioms AnchorLift.column_return
#print axioms AnchorLift.form_base
#print axioms AnchorLift.anchor_columns
#print axioms AnchorLift.direct_anchor
