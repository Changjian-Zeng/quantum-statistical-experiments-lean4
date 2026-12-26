import QuantumCommon.ArcSpectral

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory CatalystCenterPetz
open scoped ComplexOrder MatrixOrder Kronecker
variable {d a k : ℕ} {σ : Type}
  {X : σ → Matrix (Fin d) (Fin d) ℂ} {D : σ → Matrix (Fin a) (Fin a) ℂ}
  {E P : Matrix (Fin d) (Fin d) ℂ} {Q : Matrix (Fin a) (Fin a) ℂ}
  {K : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ}

open Filter Topology

def arcWord (X : σ → Matrix (Fin d) (Fin d) ℂ) (hx : ∀ i, (X i).PosDef)
    (l : List σ) (z : ℂ) : Matrix (Fin d) (Fin d) ℂ := (l.map fun i => arcPath (hx i) z).prod

theorem arcWord_zero (hx : ∀ i, (X i).PosDef) (l : List σ) : arcWord X hx l 0 = 1 := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [arcWord,List.map_cons,List.prod_cons,arcPath_zero,one_mul] at ih ⊢; exact ih

theorem arcWord_one (hx : ∀ i, (X i).PosDef) (l : List σ) :
    arcWord X hx l 1 = (l.map X).prod := by simp only [arcWord,arcPath_one]

theorem arcWord_joint (hx : ∀ i, (X i).PosDef) (hd : ∀ i, (D i).PosDef)
    (h : ∀ i, K * (X i ⊗ₖ D i) = (X i ⊗ₖ D i) * K) (l : List σ) (z : ℂ) :
    K * (arcWord X hx l z ⊗ₖ arcWord D hd l z) = (arcWord X hx l z ⊗ₖ arcWord D hd l z) * K := by
  induction l with
  | nil => simp [arcWord]
  | cons i l ih =>
    change K * ((arcPath (hx i) z * arcWord X hx l z) ⊗ₖ (arcPath (hd i) z * arcWord D hd l z)) =
      ((arcPath (hx i) z * arcWord X hx l z) ⊗ₖ (arcPath (hd i) z * arcWord D hd l z)) * K
    rw [mul_kronecker_mul]
    exact Commute.mul_right (arc_joint (hx i) (hd i) (h i) z) ih

def arcEntire (A : ℂ → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ i j, Differentiable ℂ (fun z => A z i j)

theorem arcEntire.const (A : Matrix (Fin d) (Fin d) ℂ) : arcEntire (fun _ => A) :=
  fun _ _ => differentiable_const _

theorem arcEntire.mul {A B : ℂ → Matrix (Fin d) (Fin d) ℂ} (ha : arcEntire A) (hb : arcEntire B) :
    arcEntire (fun z => A z * B z) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Differentiable.fun_sum fun l _ => (ha i l).mul (hb l j)

set_option maxRecDepth 5000 in
theorem arcPath_entire (h : E.PosDef) : arcEntire (arcPath h) := by
  let V : Matrix (Fin d) (Fin d) ℂ := h.isHermitian.eigenvectorUnitary.val
  let B : ℂ → Matrix (Fin d) (Fin d) ℂ := fun z => diagonal (fun i => arcValue (h.isHermitian.eigenvalues i) z)
  have hb : arcEntire B := by
    intro i j
    by_cases e : i = j
    · subst j
      simp only [B,diagonal_apply_eq,arcValue]
      exact ((differentiable_const _).mul differentiable_id).cexp
    · simp only [B,diagonal_apply_ne _ e]
      exact differentiable_const _
  exact ((arcEntire.const V).mul hb).mul (arcEntire.const Vᴴ)

theorem arcWord_entire (hx : ∀ i, (X i).PosDef) (l : List σ) : arcEntire (arcWord X hx l) := by
  induction l with
  | nil => exact arcEntire.const 1
  | cons i l ih => exact (arcPath_entire (hx i)).mul ih

def arcCorner (P : Matrix (Fin d) (Fin d) ℂ) (X : σ → Matrix (Fin d) (Fin d) ℂ)
    (hx : ∀ i, (X i).PosDef) (l : List σ) (z : ℂ) := P * arcWord X hx l z * P

theorem arcCorner_entire (hx : ∀ i, (X i).PosDef) (l : List σ) :
    arcEntire (arcCorner P X hx l) :=
  ((arcEntire.const P).mul (arcWord_entire hx l)).mul (arcEntire.const P)

theorem arcCorner_near (hp : P * P = P) (hn : P ≠ 0) (hx : ∀ i, (X i).PosDef) (l : List σ) :
    ∀ᶠ z in nhds (0 : ℂ), arcCorner P X hx l z ≠ 0 := by
  obtain ⟨i,j,hij⟩ : ∃ i j, P i j ≠ 0 := by
    by_contra! h
    exact hn (Matrix.ext h)
  have he : arcCorner P X hx l 0 i j ≠ 0 := by rw [arcCorner,arcWord_zero,mul_one,hp];exact hij
  filter_upwards [((arcCorner_entire (P := P) hx l i j).continuous.continuousAt).eventually_ne he]
    with z hz
  exact fun he => hz (congrArg (fun A => A i j) he)

end QuantumCommon
