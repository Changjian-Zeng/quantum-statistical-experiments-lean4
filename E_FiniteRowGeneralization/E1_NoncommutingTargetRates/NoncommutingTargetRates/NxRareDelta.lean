import NcNoise
import SupportCompletion

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert SupportCompletion CentralTargetRates
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
variable {m l : ℕ} {U Q D : Type} [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    [Fintype D] [DecidableEq D] {γ b : ℝ}

omit [DecidableEq D] in
theorem rare_unit_state {A : Sq D} (ha : IsQuantumState A) :
    IsQuantumState (A ⊗ₖ (1 : Sq Unit)) := by
  refine ⟨ha.1.kronecker PosSemidef.one,?_⟩
  rw [trace_kronecker,ha.2,trace_one,Fintype.card_unit,Nat.cast_one,one_mul]

omit [DecidableEq D] in
theorem rare_unit_cost {A B : Sq D} (h : SplitCost (A - B) b) :
    SplitCost ((A ⊗ₖ (1 : Sq Unit)) - (B ⊗ₖ (1 : Sq Unit))) b := by
  obtain ⟨P,Q,hp,hq,he,ht⟩ := h
  refine ⟨_,_,hp.kronecker (PosSemidef.one (n := Unit) (R := ℂ)),
    hq.kronecker (PosSemidef.one (n := Unit) (R := ℂ)),?_,?_⟩
  · ext ⟨i,⟨⟩⟩ ⟨j,⟨⟩⟩
    simpa only [Matrix.sub_apply,kroneckerMap_apply,Matrix.one_apply_eq,mul_one]
      using congrArg (fun M => M i j) he
  · simpa only [trace_kronecker,trace_one,Fintype.card_unit,Nat.cast_one,mul_one] using ht

scoped notation "RareDiff" => (fun {m : ℕ} {U Q : Type}
    [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    (h : U) (γ : ℝ) (A : Sq (U ⊕ Q)) (Ω : Sq (Fin m → U ⊕ Q)) =>
  ManySpace m Unit (NoiseMap Q h γ A) - NoisePower m Q h γ (Ω ⊗ₖ (1 : Sq Unit)))

theorem rare_delta_norm (h : U) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    {A : Sq (U ⊕ Q)} {Ω : Sq (Fin m → U ⊕ Q)}
    (hc : SplitCost (Ω - tensorPowerMat A m) b) : ‖RareDiff h γ A Ω‖ ≤ b := by
  obtain ⟨L,hl⟩ := noise_power_cptp m Q h hg hg'
  have hh := split_post L (rare_unit_cost hc)
  rw [CPTPMap.apply_sub,hl,hl] at hh
  have he : NoisePower m Q h γ (tensorPowerMat A m ⊗ₖ (1:Sq Unit)) =
      ManySpace m Unit (NoiseMap Q h γ A) := noise_power_apply m h _ _
  rw [he] at hh
  exact (trim_close hh).norm

theorem rare_delta (h : U) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    {A : Sq (U ⊕ Q)} {Ω : Sq (Fin m → U ⊕ Q)}
    (ha : IsQuantumState A) (ho : IsQuantumState Ω) (hc : SplitCost (Ω - tensorPowerMat A m) b) :
    let Z := RareDiff h γ A Ω
    ManySpace m Unit (FloorP U Q) * Z = Z ∧ Zᴴ = Z ∧ Z.trace = 0 ∧ ‖Z‖ ≤ b := by
  obtain ⟨hs,hz,ht⟩ := noise_delta (m := m) h hg hg' ha (rare_unit_state ho)
  exact ⟨hs,hz,ht,rare_delta_norm h hg hg' hc⟩

end NoncommutingTargetRates
