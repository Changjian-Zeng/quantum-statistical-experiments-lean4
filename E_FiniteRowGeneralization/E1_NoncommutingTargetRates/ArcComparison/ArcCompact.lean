import ArcRoots
import RayTraceBound

/-! Compactness of admissible functions and closedness of their joint ordered spectra. -/
noncomputable section
namespace ArcFamily
open JointGrid CongruentForms PeakForms ExteriorPowers TraceStates SingleSign
open RayForms Matrix QCert Real Set
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {L : Type} [Fintype L] {c : L → ℝ} {g : Packet L → ℝ}

theorem packet_window (c : L → ℝ) (X : Packet L) :
    ∃ a b : ℝ, (Nonempty X.D → 0 < a) ∧ ∀ g, Ordinary c g → a ≤ g X ∧ g X ≤ b := by
  let Y := packetOf (fun _ : L => (1 : Sq X.D)) (fun _ => PosDef.one)
  let r (i : L) := ((1 : Sq X.D)⁻¹ * X.val i).trace.re
  let s (i : L) := ((X.val i)⁻¹ * (1 : Sq X.D)).trace.re
  let w := exp (∑ i, s i * c i)
  have pw : 0 < w := exp_pos _
  let d := (Fintype.card X.D : ℝ)
  have bound {A B : Sq X.D} (ha : A.PosDef) (hb : B.PosDef) :
      A ≤ exp (B⁻¹ * A).trace.re • B := by
    refine (trace_dominate ha.posSemidef hb).2.trans ?_
    exact smul_le_smul_of_nonneg_right
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) hb.posSemidef.nonneg
  refine ⟨d / w, exp (∑ i, r i * c i) * d, fun nx => div_pos
    (Nat.cast_pos.mpr (@Fintype.card_pos _ _ nx)) pw, fun f h => ?_⟩
  have ey : f Y = d := by
    have e := ordinary_diagonal h Y (1 : Sq Y.D) (by simp) (by simp)
      (fun _ _ => 0) (by intro i; have hi : Y.val i = 1 := rfl; simp [hi])
    simp only [zero_mul, Finset.sum_const_zero, exp_zero, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one] at e
    exact e
  have l : f Y ≤ w * f X := ordinary_bound h s (fun _ => PosDef.one) X.hp fun i => bound PosDef.one (X.hp i)
  have u : f X ≤ exp (∑ i, r i * c i) * f Y :=
    ordinary_bound h r X.hp (fun _ => PosDef.one) fun i => bound (X.hp i) PosDef.one
  rw [ey] at l u
  exact ⟨(div_le_iff₀' pw).mpr l, u⟩

theorem ordinary_compact (nn : ∀ i, 0 ≤ c i) (total : ∑ i, c i = 1) :
    IsCompact {g | Ordinary c g} := by
  choose a b pa bound using packet_window c
  refine (isCompact_Icc (a := a) (b := b)).of_isClosed_subset ?_ fun g h =>
    ⟨fun X => (bound X g h).1, fun X => (bound X g h).2⟩
  apply isClosed_of_closure_subset
  intro f hf
  have closed {S : Set (Packet L → ℝ)} (hs : IsClosed S) (q : ∀ g, Ordinary c g → g ∈ S) :
      f ∈ S := closure_minimal (fun g hg => q g hg) hs hf
  refine ⟨nn, by rw [total]; exact one_pos, fun X n => (pa X n).trans_le ?_,
    fun X Y => ?_, fun X Y => ?_, fun x => ?_, fun X Y U l r e => ?_, ?_⟩
  · exact closed (isClosed_le (continuous_const (y := a X)) (continuous_apply X))
      fun g h => (bound X g h).1
  · exact closed (isClosed_eq (continuous_apply (X.sum Y))
      ((continuous_apply X).add (continuous_apply Y))) fun g h => h.add X Y
  · exact closed (isClosed_eq (continuous_apply (X.prod Y))
      ((continuous_apply X).mul (continuous_apply Y))) fun g h => h.mul X Y
  · exact closed (isClosed_eq (continuous_apply (scalarInput x))
      (continuous_const (y := exp (∑ i, x i * c i)))) fun g h => h.scalar x
  · exact closed (isClosed_eq (continuous_apply X) (continuous_apply Y))
      fun g h => h.unitary X Y U l r e
  · intro D _ _ X Y px py e
    exact closed (isClosed_le (continuous_apply (packetOf X px)) (continuous_apply (packetOf Y py)))
      fun g h => h.mono px py e

variable {J : Type*} (W : J → Packet L)
abbrev Columns := ∀ j, Column (W j)

def ordinaryImage (c : L → ℝ) (W : J → Packet L) : Set (Columns W) :=
  {x | ∃ g, Ordinary c g ∧ ∀ j, Roots g (W j) (x j)}

theorem image_closed (nn : ∀ i, 0 ≤ c i) (total : ∑ i, c i = 1) :
    IsClosed (ordinaryImage c W) := by
  let K := {g | Ordinary c g}
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (ordinary_compact nn total)
  let S : Set (Columns W × K) := {p | ∀ j, Roots p.2.val (W j) (p.1 j)}
  have eq : ordinaryImage c W = Prod.fst '' S := by
    ext x
    constructor
    · rintro ⟨g, h, hx⟩
      exact ⟨(x, ⟨g, h⟩), hx, rfl⟩
    · rintro ⟨⟨x, g⟩, hx, rfl⟩
      exact ⟨g.val, g.property, hx⟩
  rw [eq]
  apply isClosedMap_fst_of_compactSpace
  apply isClosed_of_closure_subset
  intro p hp j
  have closed {V : Set (Columns W × K)} (hv : IsClosed V) (q : ∀ w ∈ S, w ∈ V) :
      p ∈ V := closure_minimal q hv hp
  have col : Continuous (fun w : Columns W × K => w.1 j) :=
    (continuous_apply j).comp continuous_fst
  have el (i : Fin (Fintype.card (W j).D)) := (continuous_apply i).comp col
  have obs (X : Packet L) : Continuous (fun w : Columns W × K => w.2.val X) :=
    (continuous_apply X).comp (continuous_subtype_val.comp continuous_snd)
  have sym (A) (a : Exterior (W j) A) (n : ℕ) : symmetric (p.1 j) n = p.2.val (A n) :=
    closed (isClosed_eq ((symmetric_continuous _ n).comp col) (obs (A n)))
      fun w hw => (hw j).exterior A a n
  refine ⟨?_, fun i k h => ?_, ?_, sym⟩
  · obtain ⟨A, a, _⟩ := exterior_rows (W j)
    refine symmetric_pos (fun i => ?_) ?_
    · exact closed (isClosed_le (continuous_const (y := 0)) (el i))
        fun w hw => ((hw j).pos i).le
    · rw [sym A a]
      exact (show Ordinary c p.2.val from p.2.property).pos _ ((exterior_inhabited a _).mpr (by simp))
  · exact closed (isClosed_le (el k) (el i)) fun w hw => (hw j).ordered h
  · exact closed (isClosed_eq (continuous_finsetSum _ fun i _ => el i) (obs (W j)))
      fun w hw => (hw j).sum

end ArcFamily
