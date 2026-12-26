import ArcResult

noncomputable section
namespace ArcOrder
open Matrix QuantumCommon QCert BlockDiagMemory WordFixed SlopeForms CircleRead PeakForms
open JointGrid SingleSign CongruentForms TargetForms DiskForms
set_option maxHeartbeats 1600000

variable {L : Type}

def traceRatio (x : ℝ) (F : ∀ W : Packet L, Sq W.D) (q : ℝ) (X Y : Packet L) : Prop :=
  0 < -Real.log (traceValue F q Y) ∧
    x = (-Real.log (traceValue F q X)) / (-Real.log (traceValue F q Y))

def rowRatio [Fintype L] [DecidableEq L] (x : ℝ) (w : L → ℝ) (X Y : Packet L) : Prop :=
  ((∀ l, 0 < w l) ∧ ∃ a b : PhaseLabel (Option L), Steps a ∧ Steps b ∧
    (∀ l, 0 < marginal a b l) ∧
    traceRatio x (directPair a b) (∑ l, w l * marginal a b l)⁻¹ (plusInput X) (plusInput Y)) ∨
  (∃ b, w b < 0 ∧ (∀ l, l ≠ b → 0 < w l) ∧ ∃ i : PhaseLabel L, Steps i ∧
    (∀ l, l ≠ b → 0 < freq i l) ∧
    traceRatio x (directRead i) (singleOrder b w (freq i)) (minusInput b X) (minusInput b Y))

theorem trace_ratio_lower {x R : ℝ} {F : ∀ W : Packet L, Sq W.D} {q : ℝ} {X Y : Packet L}
    (p : AtSlope R F q X Y) (e : traceRatio x F q X Y) : R ≤ x := by
  rw [e.2]
  exact (le_div_iff₀ e.1).mpr p

theorem trace_ratio_bound {R : ℝ} {F : ∀ W : Packet L, Sq W.D} {q : ℝ} {X Y : Packet L}
    (r : 0 ≤ R) (z : AtSlope 0 F q X Y) (p : ∀ x, traceRatio x F q X Y → R ≤ x) :
    AtSlope R F q X Y := by
  rcases lt_or_ge 0 (-Real.log (traceValue F q Y)) with h | h
  · exact (le_div_iff₀ h).mp (p _ ⟨h, rfl⟩)
  · unfold AtSlope at z
    rw [zero_mul] at z
    exact (mul_nonpos_of_nonneg_of_nonpos r h).trans z

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {u : Charts Z} {v : Charts B}
    {hz : ∀ i, IsQuantumState (Z i)} {hy : ∀ i, IsQuantumState (B i)} {R : ℝ}

def directValues (u : Charts Z) (v : Charts B) (hz : ∀ i, IsQuantumState (Z i))
    (hy : ∀ i, IsQuantumState (B i)) : Set ℝ :=
  {x | Nonempty u.F ∧ ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K), Nonempty K ∧
    ∃ (a : K → Fin 2) (s : K → ℝ), RationalRows a s ∧
      rowRatio x s (sample u hz a s) (sample v hy a s)}

theorem direct_lower (p : Nonempty u.F → DirectRows u v hz hy R) :
    R ∈ lowerBounds (directValues u v hz hy) := by
  rintro x ⟨n, K, fk, dk, nk, a, s, t, h⟩
  have b := p n K a s t
  rcases h with ⟨g, i, j, hi, hj, hm, e⟩ | ⟨l, hl, g, i, hi, hm, e⟩
  · exact trace_ratio_lower (b.1 g i j hi hj hm) e
  · exact trace_ratio_lower (b.2 l hl g i hi hm) e

theorem direct_of_lower (r : 0 ≤ R) (z : Nonempty u.F → DirectRows u v hz hy 0)
    (p : R ∈ lowerBounds (directValues u v hz hy)) : Nonempty u.F → DirectRows u v hz hy R := by
  intro n K fk dk nk a s t
  have b := z n K a s t
  constructor
  · intro g i j hi hj hm
    exact trace_ratio_bound r (b.1 g i j hi hj hm) fun x e =>
      p ⟨n, K, fk, dk, nk, a, s, t, Or.inl ⟨g, i, j, hi, hj, hm, e⟩⟩
  · intro l hl g i hi hm
    exact trace_ratio_bound r (b.2 l hl g i hi hm) fun x e =>
      p ⟨n, K, fk, dk, nk, a, s, t, Or.inr ⟨l, hl, g, i, hi, hm, e⟩⟩

end ArcOrder
#print axioms ArcOrder.traceRatio
#print axioms ArcOrder.rowRatio
#print axioms ArcOrder.trace_ratio_lower
#print axioms ArcOrder.trace_ratio_bound
#print axioms ArcOrder.directValues
#print axioms ArcOrder.direct_lower
#print axioms ArcOrder.direct_of_lower
