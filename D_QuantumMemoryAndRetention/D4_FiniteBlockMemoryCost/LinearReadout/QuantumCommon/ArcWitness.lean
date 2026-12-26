import QuantumCommon.ArcWord
import QuantumCommon.PeakGram
import QuantumCommon.PolarScalar

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory CatalystCenterPetz
open scoped ComplexOrder MatrixOrder Kronecker
variable {d a k : ℕ} {σ : Type}
  {X : σ → Matrix (Fin d) (Fin d) ℂ} {D : σ → Matrix (Fin a) (Fin a) ℂ}
  {E P : Matrix (Fin d) (Fin d) ℂ} {Q : Matrix (Fin a) (Fin a) ℂ}
  {K : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ}

open Filter Topology
variable {r : ℕ} {L : Fin r → Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ}

theorem arc_words_scalar [NeZero d] [NeZero a]
    (hx : ∀ i, (X i).PosDef) (hd : ∀ i, (D i).PosDef)
    (hp : arcAdmissible L E P Q)
    (hm : ∀ P' Q', arcAdmissible L E P' Q' → P.rank ≤ P'.rank)
    (hl : ∀ j, (L j).IsHermitian)
    (hc : ∀ j i, L j * (X i ⊗ₖ D i) = (X i ⊗ₖ D i) * L j)
    (l : List σ) : ∃ c : ℂ, P * (l.map X).prod * P = c • P := by
  have had := hp
  obtain ⟨hP,hn,_,hQ,hn',_⟩ := hp
  have hh : ∃ c : ℂ, arcCorner P X hx l 1 = c • P := by
    apply polar_scalar (arcCorner P X hx l) (arcCorner_entire hx l)
      (by rw [arcCorner,arcWord_zero,mul_one,hP.2]) hP.1
      (fun z => by simp only [arcCorner,← Matrix.mul_assoc,hP.2])
    filter_upwards [arcCorner_near hP.2 hn hx l, arcCorner_near hQ.2 hn' hd l] with z h1 h2
    exact peak_gram had hm hl (fun j => arcWord_joint hx hd (hc j) l z) h1 h2
  simpa only [arcCorner,arcWord_one] using hh

end QuantumCommon
