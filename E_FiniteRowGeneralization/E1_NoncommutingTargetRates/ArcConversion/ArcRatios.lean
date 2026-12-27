import TableDirections
import ScalePhysical

noncomputable section
namespace PacketSystems
open Matrix QCert BlockDiagMemory JointGrid QuantumCommon CongruentForms
open OrderFamily Filter Real
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1100000
variable {T : Type}
open scoped ENNReal
variable [Fintype T] [DecidableEq T] {X Y : States T} {R : ℝ}

/-- Each datum is a pair of step functions on arcs, with a joint frequency constraint. -/
inductive Probe (T : Type) [Fintype T] where
  | direct (c : T → ℝ) (p : ∀ i, 0 ≤ c i) (e : ∑ i, c i = 1) (s : ArcFamily.Partition c)
  | inverse (b : T) (c : T → ℝ) (p : ∀ i, 0 ≤ c i) (k : 1 < ∑ i, c i)
      (e : c b = 1) (s : ArcFamily.Partition c)

def Probe.eval (p : Probe T) (X : States T) : ℝ :=
  match p with
  | .direct _ _ _ s => -log (ArcFamily.value s X.val.val)
  | .inverse b _ _ _ _ s => log (elevated b s X.val.val)

def cutoff (X Y : States T) (R : ℝ) : Prop := ∀ p : Probe T, R * p.eval Y ≤ p.eval X

theorem cutoff_iff : cutoff X Y R ↔ lowerTables X.val.val Y.val.val R ∧
    ∀ i, upperTables i X.val.val Y.val.val R := by
  constructor
  · intro h
    refine ⟨fun c p e s => ?_,fun i c p k e s => h (.inverse i c p k e s)⟩
    have q := h (.direct c p e s)
    simpa only [Probe.eval,mul_neg,neg_le_neg_iff] using q
  rintro ⟨l,u⟩ (⟨c,p,e,s⟩|⟨b,c,p,k,e,s⟩)
  · simpa only [Probe.eval,mul_neg,neg_le_neg_iff] using l c p e s
  exact u b c p k e s

theorem Probe.nonneg (p : Probe T) (Z : States T) : 0 ≤ p.eval Z := by
  have e : Respects Z Z := fun _ _ h => h
  have a : cutoff Z Z 0 := cutoff_iff.mpr (table_directions e le_rfl
    (fun f hf => by rw [zero_mul];exact hf.pos _))
  simpa only [zero_mul] using a p

def arcInf (X Y : States T) : ℝ≥0∞ :=
  ⨅ p : {s : Probe T // 0 < s.eval Y}, ENNReal.ofReal (p.val.eval X / p.val.eval Y)

theorem arcInf_iff :
    ENNReal.ofReal R ≤ arcInf X Y ↔ cutoff X Y R := by
  rw [arcInf,le_iInf_iff]
  constructor
  · intro h p
    rcases (p.nonneg Y).eq_or_lt with e|g
    · rw [← e,mul_zero]
      exact p.nonneg X
    exact (le_div_iff₀ g).mp ((ENNReal.ofReal_le_ofReal_iff
      (div_nonneg (p.nonneg X) g.le)).mp (h ⟨p,g⟩))
  exact fun h p => ENNReal.ofReal_le_ofReal ((le_div_iff₀ p.property).mpr (h _))

omit [DecidableEq T] in
theorem stable_cutoff (h : Respects X Y) : ENNReal.ofReal R ≤ rate X Y ↔
    ∀ f : States T → ℝ, Stable X f → R * f Y ≤ f X := by
  rw [rate_formula h,le_iInf_iff]
  have a (f : States T → ℝ) (hf : Stable X f) :
      ENNReal.ofReal R ≤ (ENNReal.ofReal (f Y))⁻¹ ↔ R * f Y ≤ f X := by
    rw [hf.unit]
    rcases (hf.pos Y).eq_or_lt with e|p
    · simp [← e]
    rw [← ENNReal.ofReal_inv_of_pos p,ENNReal.ofReal_le_ofReal_iff (inv_pos.mpr p).le,
      ← one_div,le_div_iff₀ p]
  exact ⟨fun g f hf => (a f hf).mp (g ⟨f,hf,trichotomy hf⟩),
    fun g f => (a f.val f.property.1).mpr (g f.val f.property.1)⟩

end PacketSystems
