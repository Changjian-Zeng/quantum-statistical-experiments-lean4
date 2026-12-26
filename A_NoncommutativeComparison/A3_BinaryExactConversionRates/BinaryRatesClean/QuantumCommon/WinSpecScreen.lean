import QuantumCommon.WinSpecBasis

/-! Passing from an arbitrary diagonal presentation to the actual spectral
screen. The scale and the range of labels are preserved simultaneously. -/

noncomputable section
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder
set_option maxHeartbeats 1400000

variable {U V H G I : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  [Fintype H] [DecidableEq H] [Fintype G] [DecidableEq G]
  {x : U → ℝ} {y : V → ℝ} {a : U → ℕ} {b : V → ℕ} {r : ℝ} {K : ℕ}

theorem winSpec_embedded {A : Sq H} {B : Sq G} {P : Matrix U H ℂ} {Q : Matrix V G ℂ}
    {J : Matrix H I ℂ} {L : Matrix G I ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hp : Pᴴ * P = 1) (hq : Qᴴ * Q = 1)
    (he : realDiag x * P = P * A) (hf : realDiag y * Q = Q * B)
    (hr : 0 < r) (ha : ∀ i, a i ≤ K) (hb : ∀ i, b i ≤ K)
    (hx₀ : ∀ i, 2^a i * r ≤ (x i)⁻¹) (hy₀ : ∀ i, (y i)⁻¹ ≤ 2^b i * r)
    (hi : BinInterval (binEffects (P * J)) (binEffects (Q * L)) a b) :
    BinScreen A B J L K := by
  obtain ⟨hp₁,he₁⟩ := winSpec_basis hA hp he
  obtain ⟨hq₁,hf₁⟩ := winSpec_basis hB hq hf
  have hx (j : H) : winSpecLo K r (hA.1.eigenvalues j) ≤ K ∧
      2^winSpecLo K r (hA.1.eigenvalues j) * r ≤ (hA.1.eigenvalues j)⁻¹ := by
    obtain ⟨i,e⟩ := winSpec_support hp₁ he₁ j
    rw [← e]
    have h := winSpecLo_best (ha i) (hx₀ i)
    exact ⟨h.1,h.2.1⟩
  have hy (j : G) : winSpecHi K r (hB.1.eigenvalues j) ≤ K ∧
      (hB.1.eigenvalues j)⁻¹ ≤ 2^winSpecHi K r (hB.1.eigenvalues j) * r := by
    obtain ⟨i,e⟩ := winSpec_support hq₁ hf₁ j
    rw [← e]
    have h := winSpecHi_best (hb i) (hy₀ i)
    exact ⟨h.1,h.2.1⟩
  refine ⟨hA,hB,fun i => winSpecLo K r (hA.1.eigenvalues i),
    fun i => winSpecHi K r (hB.1.eigenvalues i),r,hr,fun j => (hx j).1,
    fun j => (hy j).1,fun j => (hx j).2,fun j => (hy j).2,?_⟩
  intro z hz hz'
  have h := winSpec_interval ha hb hx₀ hy₀ hi z hz hz'
  rw [winSpec_compress hA hp he J (fun s => binSum z (winSpecLo K r s)),
      winSpec_compress hB hq hf L (fun s => binSum z (winSpecHi K r s + 1))] at h
  exact h

theorem winSpec_screen {J : Matrix U I ℂ} {L : Matrix V I ℂ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hr : 0 < r) (ha : ∀ i, a i ≤ K) (hb : ∀ i, b i ≤ K)
    (hx₀ : ∀ i, 2^a i * r ≤ (x i)⁻¹) (hy₀ : ∀ i, (y i)⁻¹ ≤ 2^b i * r)
    (hi : BinInterval (binEffects J) (binEffects L) a b) :
    BinScreen (realDiag x) (realDiag y) J L K := by
  apply winSpec_embedded (P := 1) (Q := 1) (realDiag_pos hx) (realDiag_pos hy)
    (by simp) (by simp) (by simp) (by simp) hr ha hb hx₀ hy₀
  simpa only [Matrix.one_mul] using hi

end QuantumCommon
