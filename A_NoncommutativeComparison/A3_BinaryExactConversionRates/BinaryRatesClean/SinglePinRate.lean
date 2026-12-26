import SinglePinValue

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge WordFixed AnchorLift
open AnchorRates Real Filter
open JointGrid (OpenPowers Packet Full blockChart)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 2400000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {k k₀ a b : ℕ} {r R : ℝ}

open scoped ENNReal Classical
open CatalystCenterPetz (asymptoticRateOf)


theorem pin_floor_iff {F : ℕ → ℕ → Prop} (s : BlockStable F) :
    ENNReal.ofReal R ≤ asymptoticRateOf F ↔
      ∀ r : ℝ, 0 ≤ r → r < R → EventuallyFloor F r := by
  rw [rate_eq_floor s]
  constructor
  · intro h r hr lt
    by_contra bad
    apply lt.not_ge
    apply (ENNReal.ofReal_le_ofReal_iff hr).mp
    refine h.trans (sSup_le ?_)
    rintro _ ⟨a,⟨_,N,t⟩,rfl⟩
    apply ENNReal.ofReal_le_ofReal
    by_contra! low
    exact bad ⟨N,fun n hn => s.down (t n hn)
      (Nat.floor_mono (mul_le_mul_of_nonneg_right low.le (Nat.cast_nonneg n)))⟩
  · intro h
    let x := sSup (ENNReal.ofReal '' eventualRates F)
    change ENNReal.ofReal R ≤ x
    by_cases top : x = ⊤
    · rw [top]; exact le_top
    have b : R ≤ x.toReal := by
      by_contra! l
      obtain ⟨r,p,q⟩ := exists_between l
      have a : 0 ≤ r := ENNReal.toReal_nonneg.trans p.le
      have t : ENNReal.ofReal r ≤ x := le_sSup ⟨r,⟨a,h r a q⟩,rfl⟩
      exact p.not_ge ((ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
        (t.trans_eq (ENNReal.ofReal_toReal top).symm))
    exact (ENNReal.ofReal_le_ofReal b).trans_eq (ENNReal.ofReal_toReal top)

theorem pin_value_eq {x y : ℝ≥0∞} (up : x ≤ y)
    (h : ∀ R : ℝ, ENNReal.ofReal R ≤ y → ENNReal.ofReal R ≤ x) : x = y := by
  apply le_antisymm up
  by_cases top : y = ⊤
  · by_contra! low
    have ne := (low.trans_le le_top).ne
    have q := h (x.toReal + 1) (by rw [top]; exact le_top)
    replace q := q.trans_eq (ENNReal.ofReal_toReal ne).symm
    have b := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp q
    exact (lt_add_one _).not_ge b
  · exact (ENNReal.ofReal_toReal top).symm.trans_le
      (h _ (ENNReal.ofReal_toReal top).le)

variable (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hZ : LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (hY : LinearMap.range (Y 0).mulVecLin ≤ LinearMap.range (Y 1).mulVecLin)
    (u : Charts Z) (v : Charts Y)
include hz hy hZ hY

omit hZ in
theorem single_pin_rate (lt : LinearMap.range (Z 0).mulVecLin < LinearMap.range (Z 1).mulVecLin)
    (k₀ : ℕ) :
    asymptoticRateOf (plainBlocks Z Y) = gridValue hz hy u v k₀ := by
  refine pin_value_eq (pin_value_upper hz hy lt.le hY u v k₀) fun R h => ?_
  apply (pin_floor_iff (plain_stable Z Y (fun i => (hz i).2) (fun i => (hy i).2))).mpr
  exact fun _ => single_pin_strict hz hy hY u v lt
    ((pin_value_iff hz hy lt.le hY u v k₀).mp h)

omit hZ in
theorem single_pin_iff (lt : LinearMap.range (Z 0).mulVecLin < LinearMap.range (Z 1).mulVecLin)
    (k₀ : ℕ) :
    (∀ r : ℝ, 0 ≤ r → r < R → EventuallyFloor (plainBlocks Z Y) r) ↔
      GridBound hz hy u v k₀ R := by
  rw [← pin_floor_iff (plain_stable Z Y (fun i => (hz i).2) (fun i => (hy i).2)),
    single_pin_rate hz hy hY u v lt k₀,pin_value_iff hz hy lt.le hY u v k₀]


end PinnedRates
#print axioms PinnedRates.pin_floor_iff
#print axioms PinnedRates.pin_value_eq
#print axioms PinnedRates.single_pin_rate
#print axioms PinnedRates.single_pin_iff