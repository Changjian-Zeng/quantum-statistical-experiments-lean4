import CtResetSlots

namespace CentralTargetRates
open Matrix QuantumCommon QCert BlockDiagMemory DirectionalCalibration Finset Filter Topology
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {T J D : Type} [Fintype J] [DecidableEq J] [Fintype D]
    {Y : T → Sq J} {B : D → Sq J}

theorem normalize_positive {P A R : Sq J} {q b r : ℝ} (hr : 0 ≤ r)
    (hq : 0 < q) (hA : A.PosSemidef) (ht : A.trace.re = q) (hf : P * A = A)
    (hb : b ≤ q) (h : ‖A - (q : ℂ) • R‖ ≤ b*r) :
    ∃ Z : Sq J, IsQuantumState Z ∧ P * Z = Z ∧ A = (q : ℂ) • Z ∧ ‖R - Z‖ ≤ r := by
  let Z := q⁻¹ • A
  have he : A = (q : ℂ) • Z := by rw [Complex.coe_smul,smul_inv_smul₀ hq.ne']
  refine ⟨Z,⟨hA.smul (by positivity),?_⟩,?_,he,?_⟩
  · have hu : A.trace = (q : ℂ) := (dim_trace hA).trans (congrArg Complex.ofReal ht)
    unfold Z
    rw [trace_smul,hu,Complex.real_smul,Complex.ofReal_inv,inv_mul_cancel₀ (by exact_mod_cast hq.ne')]
  · unfold Z
    rw [Matrix.mul_smul,hf]
  · rw [he,← smul_sub,norm_smul,Complex.norm_real,Real.norm_of_nonneg hq.le,norm_sub_rev] at h
    exact le_of_mul_le_mul_left (h.trans (mul_le_mul_of_nonneg_right hb hr)) hq

variable {σ : Sq J} {γ ε p : ℝ} {z π : T → D → ℝ} {ρ : T → D → Sq J} {V : T → Sq J}
    {k : ℕ}

theorem normalize_word (h : SlotPrep Y B σ γ ε p z π ρ V) (hp : 0 < p)
    (i : T) (u : Fin k → D) (A : Sq (Fin k → J)) {r : ℝ} (hr : 0 ≤ r)
    (ha : A.PosSemidef) (hf : SlotTensor (B ∘ u) * A = A)
    (ht : A.trace.re = law (π i) k u)
    (he : (∀ j, B (u j) * Y i ≠ 0) →
      ‖A - (law (π i) k u : ℂ) • SlotTensor (ρ i ∘ u)‖ ≤ p^k * r) :
    ∃ Z : Sq (Fin k → J), IsQuantumState Z ∧ SlotTensor (B ∘ u) * Z = Z ∧
      A = (law (π i) k u : ℂ) • Z ∧ ‖SlotTensor (ρ i ∘ u) - Z‖ ≤ r := by
  by_cases hl : ∀ j, B (u j) * Y i ≠ 0
  · have hb : p^k ≤ law (π i) k u := by
      simpa only [prod_const,card_univ,Fintype.card_fin,law] using
        (Finset.prod_le_prod₀ (s := univ) (fun _ _ => hp.le) (fun j _ => h.lower i (u j) (hl j)))
    exact normalize_positive hr ((pow_pos hp k).trans_le hb) ha ht hf hb (he hl)
  push Not at hl
  obtain ⟨j,hj⟩ := hl
  have hz : law (π i) k u = 0 := Finset.prod_eq_zero (mem_univ j) (h.off _ _ hj)
  have ha' : A = 0 := ha.trace_eq_zero_iff.mp
    ((dim_trace ha).trans (by change (A.trace.re : ℂ) = 0; rw [ht,hz,Complex.ofReal_zero]))
  refine ⟨_,slot_tensor_state (ρ i ∘ u) (fun j => h.state i _),?_,by simp [hz,ha'],by simpa⟩
  rw [slot_tensor_mul]
  simp only [Function.comp_def,h.fixed]

end CentralTargetRates
