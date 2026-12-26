import PinnedPairRing
import PinnedRingScale

noncomputable section
namespace PinnedRates.Faithful
open JointGrid (Packet)
open Matrix QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 2000000

def scale {c : ℝ≥0} (hc : 0 < c) (X : Packet (Fin 2)) : Packet (Fin 2) where
  D := X.D
  val i := (c : ℝ) • X.val i
  hp i := (X.hp i).smul (NNReal.coe_pos.mpr hc)

def rowScalar (c : ℝ≥0) : Space :=
  if h : 0 < c then tag (scale h (Packet.one (Fin 2))) else 0

theorem row_pos {c : ℝ≥0} (hc : 0 < c) :
    rowScalar c = tag (scale hc (Packet.one (Fin 2))) := dif_pos hc

theorem row_zero : rowScalar 0 = 0 := dif_neg (lt_irrefl _)

theorem row_one : rowScalar 1 = 1 := by
  rw [row_pos zero_lt_one]
  change _ = tag (Packet.one (Fin 2))
  apply tag_eq.mpr
  apply pair_reindex (Equiv.refl Unit)
  intro i
  change (1 : Sq Unit) = ((1 : ℝ≥0) : ℝ) • (1 : Sq Unit)
  rw [NNReal.coe_one,one_smul]

theorem row_mul (a b : ℝ≥0) : rowScalar (a*b) = rowScalar a * rowScalar b := by
  rcases eq_or_ne a 0 with rfl|ha
  · rw [zero_mul,row_zero,zero_mul]
  rcases eq_or_ne b 0 with rfl|hb
  · rw [mul_zero,row_zero,mul_zero]
  have p := pos_iff_ne_zero.mpr ha
  have q := pos_iff_ne_zero.mpr hb
  rw [row_pos p,row_pos q,row_pos (mul_pos p q)]
  apply Eq.symm
  apply tag_eq.mpr
  apply pair_reindex (Equiv.punitProd Unit)
  intro i
  have e := scalar_action (a:ℝ) ((b : ℝ) • (1:Sq Unit))
  rw [smul_smul, ← NNReal.coe_mul] at e
  exact e

theorem row_add (a b : ℝ≥0) : rowScalar (a+b) = rowScalar a + rowScalar b := by
  rcases eq_or_ne a 0 with rfl|ha
  · rw [zero_add,row_zero,zero_add]
  rcases eq_or_ne b 0 with rfl|hb
  · rw [add_zero,row_zero,add_zero]
  have p := pos_iff_ne_zero.mpr ha
  have q := pos_iff_ne_zero.mpr hb
  rw [row_pos p,row_pos q,row_pos (add_pos p q)]
  obtain ⟨Φ, Ψ, h, _⟩ := pinned_split (D := Unit) (NNReal.coe_pos.mpr p) (NNReal.coe_pos.mpr q)
  exact tag_eq.mpr ⟨⟨Φ,fun _ => (h 1).1⟩,⟨Ψ, fun _ => (h 1).2⟩⟩

def rowMap : ℝ≥0 →+* Space where
  toFun := rowScalar
  map_zero' := row_zero
  map_one' := row_one
  map_mul' := row_mul
  map_add' := row_add

instance packetAlgebra : Algebra ℝ≥0 Space := rowMap.toAlgebra

theorem smul_tag {c : ℝ≥0} (hc : 0 < c) (X : Packet (Fin 2)) :
    c • tag X = tag (scale hc X) := by
  change rowScalar c * tag X = _
  rw [row_pos hc]
  apply tag_eq.mpr
  apply pair_reindex (Equiv.punitProd X.D)
  exact fun i => scalar_action c (X.val i)

theorem rel_smul {x y : Space} (h : Rel x y) (c : ℝ≥0) : Rel (c • x) (c • y) := by
  rw [Algebra.smul_def,Algebra.smul_def,mul_comm _ x,mul_comm _ y]
  exact rel_mul h _

theorem tag_nonempty {X : Packet (Fin 2)} (hx : tag X ≠ 0) : Nonempty X.D := by
  by_contra he
  let _ : IsEmpty X.D := not_nonempty_iff.mp he
  change tag X ≠ tag (Packet.zero (Fin 2)) at hx
  exact hx (tag_eq.mpr (pair_reindex (Equiv.equivOfIsEmpty X.D Empty)
    (fun _ => Subsingleton.elim _ _)))

def rowMass (i : Fin 2) : Space → ℝ :=
  Quotient.lift (s := packetSetoid) (fun X => (X.val i).trace.re) (by
    intro X Y h
    change Mutual X Y at h
    exact congrArg Complex.re (pair_trace h.1 i))

def mass (i : Fin 2) : Space →+* ℝ := by
  refine { toFun := rowMass i
           map_zero' := ?_
           map_one' := ?_
           map_add' := ?_
           map_mul' := ?_ }
  · change (1 : Sq Unit).trace.re = 1
    simp [Matrix.trace]
  · intro x y
    obtain ⟨X, rfl⟩ := tag_surj x
    obtain ⟨Y, rfl⟩ := tag_surj y
    change (X.val i ⊗ₖ Y.val i).trace.re =
      (X.val i).trace.re * (Y.val i).trace.re
    have im := (Complex.nonneg_iff.mp (X.hp i).posSemidef.trace_nonneg).2
    rw [trace_kronecker, Complex.mul_re, ← im, zero_mul, sub_zero]
  · change (1 : Sq Empty).trace.re = 0
    simp [Matrix.trace]
  · intro x y
    obtain ⟨X, rfl⟩ := tag_surj x
    obtain ⟨Y, rfl⟩ := tag_surj y
    change (fromBlocks (X.val i) 0 0 (Y.val i)).trace.re =
      (X.val i).trace.re + (Y.val i).trace.re
    simp [Matrix.trace, Fintype.sum_sum_type]

theorem mass_tag (i : Fin 2) (X : Packet (Fin 2)) :
    mass i (tag X) = (X.val i).trace.re := rfl

theorem mass_eq (i : Fin 2) {x y : Space} (h : Rel x y) : mass i x = mass i y := by
  obtain ⟨X, rfl⟩ := tag_surj x
  obtain ⟨Y, rfl⟩ := tag_surj y
  exact congrArg Complex.re (pair_trace (rel_tag.mp h) i)

theorem mass_pos (i : Fin 2) {x : Space} (h : x ≠ 0) : 0 < mass i x := by
  obtain ⟨X, rfl⟩ := tag_surj x
  have : Nonempty X.D := tag_nonempty h
  exact (Complex.pos_iff.mp (X.hp i).trace_pos).1

theorem mass_scale (i : Fin 2) (c : ℝ≥0) (x : Space) : mass i (c • x) = (c : ℝ) * mass i x := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, map_zero, NNReal.coe_zero, zero_mul]
  obtain ⟨X, rfl⟩ := tag_surj x
  rw [smul_tag (pos_iff_ne_zero.mpr hc), mass_tag, mass_tag]
  change ((c : ℝ) • X.val i).trace.re = _
  rw [Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]

def N (x : Space) := ∀ i, mass i x = 1

theorem normal_tag (X : Packet (Fin 2)) : N (tag X) ↔ ∀ i, IsQuantumState (X.val i) := by
  constructor
  · intro h i
    exact ⟨(X.hp i).posSemidef, Complex.ext (h i)
      (Complex.nonneg_iff.mp (X.hp i).posSemidef.trace_nonneg).2.symm⟩
  · intro h i
    rw [mass_tag,(h i).2,Complex.one_re]

end PinnedRates.Faithful
#print axioms PinnedRates.Faithful.scale
#print axioms PinnedRates.Faithful.rowScalar
#print axioms PinnedRates.Faithful.row_pos
#print axioms PinnedRates.Faithful.row_zero
#print axioms PinnedRates.Faithful.row_one
#print axioms PinnedRates.Faithful.row_mul
#print axioms PinnedRates.Faithful.row_add
#print axioms PinnedRates.Faithful.rowMap
#print axioms PinnedRates.Faithful.packetAlgebra
#print axioms PinnedRates.Faithful.smul_tag
#print axioms PinnedRates.Faithful.rel_smul
#print axioms PinnedRates.Faithful.tag_nonempty
#print axioms PinnedRates.Faithful.rowMass
#print axioms PinnedRates.Faithful.mass
#print axioms PinnedRates.Faithful.mass_tag
#print axioms PinnedRates.Faithful.mass_eq
#print axioms PinnedRates.Faithful.mass_pos
#print axioms PinnedRates.Faithful.mass_scale
#print axioms PinnedRates.Faithful.N
#print axioms PinnedRates.Faithful.normal_tag