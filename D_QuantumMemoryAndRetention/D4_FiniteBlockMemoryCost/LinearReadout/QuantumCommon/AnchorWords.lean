import QuantumCommon.PairRefine
import QuantumCommon.SupportInit
import QuantumCommon.PolarSplit

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory CatalystCenterPetz
open scoped ComplexOrder MatrixOrder Kronecker
variable {d a k : ℕ} {σ : Type}
  {X : σ → Matrix (Fin d) (Fin d) ℂ} {D : σ → Matrix (Fin a) (Fin a) ℂ}
  {E P : Matrix (Fin d) (Fin d) ℂ} {Q : Matrix (Fin a) (Fin a) ℂ}
  {K : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ}

variable {r : ℕ} {L : Fin r → Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ}
  {J : Matrix (Fin d) (Fin d) ℂ} {T : Matrix (Fin a) (Fin a) ℂ}

variable {R : σ → Matrix (Fin a) (Fin a) ℂ}

/-- The right corner alone needs a nondegenerate scalar initial value.
No assumption is made on the support words of the system. -/
theorem anchor_words [NeZero d] [NeZero a]
    (hx : ∀ i, (X i).PosSemidef) (hd : ∀ i, (D i).PosSemidef)
    (hr : ∀ i, (R i).IsHermitian ∧ R i * D i = D i ∧ ∃ B, D i * B = R i)
    (hp : arcAdmissible L E P Q)
    (hm : ∀ P' Q', arcAdmissible L E P' Q' → P * P' = P' → Q * Q' = Q' → P.rank ≤ P'.rank)
    (hn : ∀ P' Q', arcAdmissible L E P' Q' → P * P' = P' → Q * Q' = Q' → Q.rank ≤ Q'.rank)
    (hd0 : scalarWords R Q)
    (hl : ∀ j, (L j).IsHermitian)
    (hc : ∀ j i, L j * (X i ⊗ₖ D i) = (X i ⊗ₖ D i) * L j)
    (l : List σ) : ∃ c : ℂ, P * (l.map X).prod * P = c • P := by
  obtain ⟨b,hb,hanch⟩ := hd0 l
  have ha : supportCorner Q D hd l 0 = b • Q := by
    rw [supportCorner,supportWord_zero hd R hr,hanch]
  obtain ⟨hP,_,_,hQ,hq,hL⟩ := id hp
  refine pair_linear hp hm hl ?_ (by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hP.2])
    (by rw [Matrix.mul_assoc,hP.2])
  intro j
  have hc' (z) : L j * (supportCorner P X hx l z ⊗ₖ supportCorner Q D hd l z) =
      (supportCorner P X hx l z ⊗ₖ supportCorner Q D hd l z) * L j := by
    rw [supportCorner,supportCorner,mul_kronecker_mul,mul_kronecker_mul]
    exact Commute.mul_right (Commute.mul_right (hL j) (supportWord_joint hx hd (hc j) l z)) (hL j)
  have hh := polar_scaled_commute (supportCorner P X hx l) (supportCorner Q D hd l)
    (supportCorner_entire hx l) (supportCorner_entire hd l) ha hb hQ.1 hq
    (fun z => by simp only [supportCorner,← Matrix.mul_assoc,hQ.2])
    (fun z h1 h2 => right_gram hp hn hl (fun t => supportWord_joint hx hd (hc t) l z) h1 h2) hc'
  simpa only [supportCorner,supportWord_one] using hh

end QuantumCommon
