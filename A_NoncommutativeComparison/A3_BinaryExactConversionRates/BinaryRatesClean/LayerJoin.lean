import RayConclusion

noncomputable section
namespace LayerForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms RayForms Real Matrix QCert QuantumCommon BlockDiagMemory

variable {L : Type} [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y : Packet L}
    {I : Type*} {M : I → ∀ W : Packet L, Sq W.D}

def StrictLayers (c : L → ℝ) (M : I → ∀ W : Packet L, Sq W.D) : Prop :=
  ∀ X Y : Packet L, Nonempty X.D → Nonempty Y.D → ∀ z θ : ℝ, 0 < θ → θ ≤ 1 →
    FixedLayers c X Y (exp z) θ → ∀ t : ℝ, t < z →
      ∃ i, exp t * topValue (M i) 1 Y ≤ topValue (M i) 1 X

theorem threshold_iff {z x y u : ℝ} (hu : 0 < u) :
    exp (z - log u) * y ≤ x ↔ exp z * y ≤ u * x := by
  rw [exp_sub, exp_log hu, div_mul_eq_mul_div, div_le_iff₀ hu, mul_comm x u]

theorem strict_iff_read : StrictLayers c M ↔ ReadsLayers c M := by
  constructor
  · intro p X Y hx hy z θ ht ub f u hu
    obtain ⟨i, hi⟩ := p X Y hx hy z θ ht ub f (z - log u) (sub_lt_self _ (log_pos hu))
    exact ⟨i, (threshold_iff (one_pos.trans hu)).mp hi⟩
  · intro p X Y hx hy z θ ht ub f t lt
    have hu : 1 < exp (z - t) := by
      simpa only [exp_zero] using exp_lt_exp.mpr (sub_pos.mpr lt)
    obtain ⟨i, hi⟩ := p X Y hx hy z θ ht ub f _ hu
    refine ⟨i, ?_⟩
    have e := (threshold_iff (exp_pos (z - t))).mpr hi
    rwa [log_exp, sub_sub_cancel] at e

def LayerTests (c : L → ℝ) (g : Packet L → ℝ) (X Y : Packet L) (a b : ℕ) : Prop :=
  (∀ i, Concentrated c i →
    traceValue (slot i) (∑ j, c j) X ^ a ≤ traceValue (slot i) (∑ j, c j) Y ^ b) ∧
  ((¬ ∃ i, Concentrated c i) →
    ∃ (I : Type) (M : I → ∀ W : Packet L, Sq W.D),
      (∀ i, Compatible (M i)) ∧ Restores c g ∧ StrictLayers c M ∧
      ∀ i, traceValue (M i) (∑ j, c j) X ^ a ≤ traceValue (M i) (∑ j, c j) Y ^ b)

theorem layer_cases {a b : ℕ} (p : LayerTests c g X Y a b) :
    RayForms.BranchCases c g X Y a b := by
  refine ⟨p.1, fun e => ?_⟩
  obtain ⟨J, T, h, r, s, q⟩ := p.2 e
  exact ⟨J, T, h, Or.inl ⟨r, strict_iff_read.mp s⟩, q⟩

end LayerForms

#print axioms LayerForms.StrictLayers
#print axioms LayerForms.threshold_iff
#print axioms LayerForms.strict_iff_read
#print axioms LayerForms.LayerTests
#print axioms LayerForms.layer_cases
