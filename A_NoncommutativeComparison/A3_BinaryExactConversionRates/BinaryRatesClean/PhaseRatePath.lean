import MixedTargets

noncomputable section
namespace ArcRates
open QuantumCommon Matrix BlockDiagMemory QCert

variable {G : Type}

theorem mix_between (ρ σ : Sq G) {a b : ℝ}
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hb : b ∈ Set.Ioo (0:ℝ) 1) (lt : a < b) :
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ firstMix ρ σ b = s • (firstMix ρ σ a + t • σ) := by
  have pa := sub_pos.mpr ha.2
  have pb := sub_pos.mpr hb.2
  let s := (1-b)/(1-a)
  let t := (b-a)/(1-b)
  have e : s * (1-a) = 1-b := div_mul_cancel₀ _ pa.ne'
  have f : s * (a+t) = b := by
    unfold s t
    field_simp
    ring
  refine ⟨s,t,div_pos pb pa,div_pos (sub_pos.mpr lt) pb,?_⟩
  rw [firstMix,firstMix,add_assoc,← add_smul,smul_add,smul_smul,smul_smul,e,f]

theorem firstMix_distinct {ρ σ : Sq G} (ne : ρ ≠ σ) {a : ℝ}
    (ha : a ∈ Set.Ioo (0:ℝ) 1) : firstMix ρ σ a ≠ σ := by
  intro e
  have h : (1-a) • ρ = (1-a) • σ := by
    rw [sub_smul (1:ℝ) a σ,one_smul]
    exact eq_sub_of_add_eq e
  exact ne (smul_right_injective _ (sub_pos.mpr ha.2).ne' h)

end ArcRates
#print axioms ArcRates.mix_between
#print axioms ArcRates.firstMix_distinct