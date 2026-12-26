import QuantumCommon.SupportArc

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory CatalystCenterPetz
open scoped ComplexOrder MatrixOrder Kronecker
variable {d a k : ℕ} {σ : Type}
  {X : σ → Matrix (Fin d) (Fin d) ℂ} {D : σ → Matrix (Fin a) (Fin a) ℂ}
  {E P : Matrix (Fin d) (Fin d) ℂ} {Q : Matrix (Fin a) (Fin a) ℂ}
  {K : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ}

open Filter Topology
def supportWord (X : σ → Matrix (Fin d) (Fin d) ℂ) (hx : ∀ i, (X i).PosSemidef)
    (l : List σ) (z : ℂ) : Matrix (Fin d) (Fin d) ℂ := (l.map fun i => supportPath (hx i) z).prod

theorem supportWord_zero (hx : ∀ i, (X i).PosSemidef)
    (S : σ → Matrix (Fin d) (Fin d) ℂ)
    (hs : ∀ i, (S i).IsHermitian ∧ S i * X i = X i ∧ ∃ D, X i * D = S i)
    (l : List σ) : supportWord X hx l 0 = (l.map S).prod := by
  have ht (i) := supportPath_zero (hx i) (hs i).1 (hs i).2.1 (hs i).2.2
  simp only [supportWord,ht]

theorem supportWord_one (hx : ∀ i, (X i).PosSemidef) (l : List σ) :
    supportWord X hx l 1 = (l.map X).prod := by simp only [supportWord,supportPath_one]

theorem supportWord_joint (hx : ∀ i, (X i).PosSemidef) (hd : ∀ i, (D i).PosSemidef)
    (h : ∀ i, K * (X i ⊗ₖ D i) = (X i ⊗ₖ D i) * K) (l : List σ) (z : ℂ) :
    K * (supportWord X hx l z ⊗ₖ supportWord D hd l z) = (supportWord X hx l z ⊗ₖ supportWord D hd l z) * K := by
  induction l with
  | nil => simp [supportWord]
  | cons i l ih =>
    change K * ((supportPath (hx i) z * supportWord X hx l z) ⊗ₖ (supportPath (hd i) z * supportWord D hd l z)) =
      ((supportPath (hx i) z * supportWord X hx l z) ⊗ₖ (supportPath (hd i) z * supportWord D hd l z)) * K
    rw [mul_kronecker_mul]
    exact Commute.mul_right (support_joint (hx i) (hd i) (h i) z) ih

set_option maxRecDepth 5000 in
theorem supportPath_entire (h : E.PosSemidef) : arcEntire (supportPath h) := by
  let V : Matrix (Fin d) (Fin d) ℂ := h.isHermitian.eigenvectorUnitary.val
  let B : ℂ → Matrix (Fin d) (Fin d) ℂ := fun z => diagonal (fun i => supportValue (h.isHermitian.eigenvalues i) z)
  have hb : arcEntire B := by
    intro i j
    by_cases e : i = j
    · subst j
      simp only [B,diagonal_apply_eq,supportValue,arcValue]
      split
      · exact differentiable_const _
      · exact ((differentiable_const _).mul differentiable_id).cexp
    · simp only [B,diagonal_apply_ne _ e]
      exact differentiable_const _
  exact ((arcEntire.const V).mul hb).mul (arcEntire.const Vᴴ)

theorem supportWord_entire (hx : ∀ i, (X i).PosSemidef) (l : List σ) : arcEntire (supportWord X hx l) := by
  induction l with
  | nil => exact arcEntire.const 1
  | cons i l ih => exact (supportPath_entire (hx i)).mul ih

def supportCorner (P : Matrix (Fin d) (Fin d) ℂ) (X : σ → Matrix (Fin d) (Fin d) ℂ)
    (hx : ∀ i, (X i).PosSemidef) (l : List σ) (z : ℂ) := P * supportWord X hx l z * P

theorem supportCorner_entire (hx : ∀ i, (X i).PosSemidef) (l : List σ) :
    arcEntire (supportCorner P X hx l) :=
  ((arcEntire.const P).mul (supportWord_entire hx l)).mul (arcEntire.const P)


theorem support_near {A : ℂ → Matrix (Fin d) (Fin d) ℂ} (ha : arcEntire A) (hn : A 0 ≠ 0) :
    ∀ᶠ z in nhds (0 : ℂ), A z ≠ 0 := by
  obtain ⟨i,j,hij⟩ : ∃ i j, A 0 i j ≠ 0 := by
    by_contra! h
    exact hn (Matrix.ext h)
  filter_upwards [((ha i j).continuous.continuousAt).eventually_ne hij] with z hz
  exact fun he => hz (congrArg (fun M => M i j) he)

end QuantumCommon
