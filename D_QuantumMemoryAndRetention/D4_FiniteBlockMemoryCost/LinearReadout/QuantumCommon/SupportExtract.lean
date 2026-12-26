import QuantumCommon.SupportInit
import QuantumCommon.SupportWord
import QuantumCommon.PolarSpan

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

variable {Y S : Fin 2 → Matrix (Fin d) (Fin d) ℂ}
    {C R : Fin 2 → Matrix (Fin a) (Fin a) ℂ}

open Filter Topology

theorem support_words_scalar [NeZero d] [NeZero a]
    (hy : ∀ i, (Y i).PosSemidef) (hd : ∀ i, (C i).PosSemidef)
    (hs : layerSupport Y S) (hr : layerSupport C R)
    (hp : arcAdmissible L E P Q)
    (hm : ∀ P' Q', arcAdmissible L E P' Q' → P * P' = P' → Q * Q' = Q' → P.rank ≤ P'.rank)
    (hx0 : scalarWords S P) (hd0 : scalarWords R Q)
    (hl : ∀ j, (L j).IsHermitian)
    (hc : ∀ j i, L j * (Y i ⊗ₖ C i) = (Y i ⊗ₖ C i) * L j)
    (l : List (Fin 2)) : ∃ c : ℂ, P * (l.map Y).prod * P = c • P := by
  obtain ⟨b,hb,hanch⟩ := hx0 l
  obtain ⟨c,hc',hanc'⟩ := hd0 l
  have ha : supportCorner P Y hy l 0 = b • P := by
    rw [supportCorner,supportWord_zero hy S hs,hanch]
  have hn : supportCorner P Y hy l 0 ≠ 0 := by rw [ha]; exact smul_ne_zero hb hp.2.1
  have hn' : supportCorner Q C hd l 0 ≠ 0 := by
    rw [supportCorner,supportWord_zero hd R hr,hanc']
    exact smul_ne_zero hc' hp.2.2.2.2.1
  have hh : ∃ c : ℂ, supportCorner P Y hy l 1 = c • P := by
    apply polar_scaled (supportCorner P Y hy l) (supportCorner_entire hy l) ha hb hp.1.1
      (fun z => by simp only [supportCorner,← Matrix.mul_assoc,hp.1.2])
    filter_upwards [support_near (supportCorner_entire hy l) hn,
      support_near (supportCorner_entire hd l) hn'] with z h1 h2
    exact nested_gram hp hm hl (fun j => supportWord_joint hy hd (hc j) l z) h1 h2
  simpa only [supportCorner,supportWord_one] using hh

end QuantumCommon
