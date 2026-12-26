import UseColumn

noncomputable section
namespace AnchorLift
open QuantumCommon QCert BlockDiagMemory Matrix
open scoped MatrixOrder ComplexOrder

variable {I O F : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype F] [DecidableEq F]

theorem fill_anchor_all (A : Sq I) (B : Sq O)
    (J : Matrix I F ℂ) (V : Matrix O F ℂ) (U : Matrix O I ℂ)
    (ha : IsQuantumState A) (hb : IsQuantumState B)
    (hj : Jᴴ * J = 1) (hv : Vᴴ * V = 1) {c : ℝ} (hc : 1 ≤ c)
    (he : U * J = V) (hu : (1 - U * Uᴴ).PosSemidef) (hp : U * A * Uᴴ ≤ c • B) :
    ∃ Φ : CPTPMap I O, (∀ X : Sq F, Φ.apply (J * X * Jᴴ) = V * X * Vᴴ) ∧
      Φ.apply A ≤ c • B := by
  have hd : ((c : ℂ) • B - U * A * Uᴴ).PosSemidef := by
    rw [Complex.coe_smul]
    exact Matrix.le_iff.mp hp
  obtain ⟨Φ,hΦ,hb'⟩ := binChannel_complete ha hb hc hj hv he hu hd
  rw [Complex.coe_smul] at hb'
  exact ⟨Φ,hΦ,Matrix.le_iff.mpr hb'⟩

theorem fill_anchor (A : Sq I) (B : Sq O) (X : Sq F)
    (J : Matrix I F ℂ) (V : Matrix O F ℂ) (U : Matrix O I ℂ)
    (ha : IsQuantumState A) (hb : IsQuantumState B)
    (hj : Jᴴ * J = 1) (hv : Vᴴ * V = 1) {c : ℝ} (hc : 1 ≤ c)
    (he : U * J = V) (hu : (1 - U * Uᴴ).PosSemidef) (hp : U * A * Uᴴ ≤ c • B) :
    ∃ Φ : CPTPMap I O, Φ.apply (J * X * Jᴴ) = V * X * Vᴴ ∧ Φ.apply A ≤ c • B := by
  obtain ⟨Φ,hΦ,hb'⟩ := fill_anchor_all A B J V U ha hb hj hv hc he hu hp
  exact ⟨Φ,hΦ X,hb'⟩

end AnchorLift
#print axioms AnchorLift.fill_anchor_all
#print axioms AnchorLift.fill_anchor
