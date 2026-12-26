import QuantumCommon.SupportMinimal
import QuantumCommon.PeakAngle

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
/-- Restrict both sides of the resolution to a chosen irreducible
summand. The restricted terms need not be projections. -/
theorem support_cut [NeZero d] [NeZero a] (hx : ∀ i, (X i).PosSemidef) (hd : ∀ i, (D i).PosSemidef)
    (he : IsMinProjIn (rowComm X) E)
    (h : ViaMemory k (fun i => X i ⊗ₖ D i) (fun i => X i ⊗ₖ D i)) :
    ∃ r, ∃ L : Fin r → Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ,
      (∑ j, L j = E ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ)) ∧
      (∀ j, (L j).IsHermitian) ∧ (∀ j, (L j).rank ≤ k) ∧
      (∀ j i, L j * (X i ⊗ₖ D i) = (X i ⊗ₖ D i) * L j) ∧
      ∀ j, L j * (E ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ)) =
        (E ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ)) * L j := by
  let T := E ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ)
  have hT : Tᴴ = T := by
    unfold T
    rw [conjTranspose_kronecker,show Eᴴ = E from he.1.2.1,
      conjTranspose_one]
  have ht : T * T = T := by unfold T;rw [← mul_kronecker_mul, he.1.2.2, one_mul]
  have hh (i) : Commute T (X i ⊗ₖ D i) := by
    change T * _ = _ * T
    unfold T
    rw [← mul_kronecker_mul, ← mul_kronecker_mul,one_mul,mul_one,he.1.1 i]
  obtain ⟨r,K,hu,hr,hk,_,hc⟩ := memory_projections _ (fun i =>
    (hx i).kronecker (hd i)) h
  refine ⟨r, fun j => T * K j * T,?_,?_,?_,?_,?_⟩
  · rw [← Matrix.sum_mul,← Matrix.mul_sum,hu,mul_one,ht]
  · intro j
    simp only [IsHermitian,conjTranspose_mul,hT,(hk j).eq,Matrix.mul_assoc]
  · exact fun j => (memory_factor_rank _ _ _).trans (hr j)
  · exact fun j i => ((hh i).mul_left (hc j i)).mul_left (hh i)
  · intro j
    change T * K j * T * T = T * (T * K j * T)
    rw [Matrix.mul_assoc,ht,← Matrix.mul_assoc,← Matrix.mul_assoc,ht]


def scalarWords (S : σ → Matrix (Fin d) (Fin d) ℂ) (P : Matrix (Fin d) (Fin d) ℂ) :=
  ∀ l : List σ, ∃ b : ℂ, b ≠ 0 ∧ P * (l.map S).prod * P = b • P

theorem scalarWords.restrict {S : σ → Matrix (Fin d) (Fin d) ℂ}
    (hs : scalarWords S J) (hj : IsOrthProj J) (hp : IsOrthProj P)
    (he : J * P = P) : scalarWords S P := by
  have hh : P * J = P := by
    simpa only [conjTranspose_mul,hp.1.eq,hj.1.eq] using congrArg Matrix.conjTranspose he
  intro l
  obtain ⟨b,hb,hl⟩ := hs l
  refine ⟨b,hb,?_⟩
  calc
    _ = P * (J * (l.map S).prod * J) * P := by
      simp only [Matrix.mul_assoc,he]
      rw [← Matrix.mul_assoc P J,hh]
    _ = b • P := by rw [hl,Matrix.mul_smul,Matrix.smul_mul,hh,hp.2]

variable {Y S : Fin 2 → Matrix (Fin d) (Fin d) ℂ}
    {C R : Fin 2 → Matrix (Fin a) (Fin a) ℂ}

theorem support_start [NeZero d] [NeZero a]
    (hy : ∀ i, (Y i).PosSemidef) (hd : ∀ i, (C i).PosSemidef)
    (hs : layerSupport Y S) (hr : layerSupport C R)
    (he : IsMinProjIn (rowComm Y) E) (hn : Y 0 * Y 1 * E ≠ 0) (hc : C 0 * C 1 ≠ 0)
    (hl : ∀ j, (L j).IsHermitian)
    (hk : ∀ j i, L j * (Y i ⊗ₖ C i) = (Y i ⊗ₖ C i) * L j)
    (ht : ∀ j, L j * (E ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ)) =
          (E ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ)) * L j) :
    ∃ J T, arcAdmissible L E J T ∧ scalarWords S J ∧ scalarWords R T := by
  have hid : IsOrthProj (1 : Matrix (Fin a) (Fin a) ℂ) := ⟨by simp [IsHermitian],one_mul _⟩
  have hcomm : (1 : Matrix (Fin a) (Fin a) ℂ) ∈ rowComm C := fun i => by rw [one_mul,mul_one]
  obtain ⟨ha,ha'⟩ := peak_angle hy hs he.1.2 he.1.1 hn
  obtain ⟨hb,hb'⟩ := peak_angle hd hr hid hcomm (by rw [mul_one];exact hc)
  obtain ⟨U,V,hu,hu',hv,hv',hg,c,e,hc',he',hU,hV⟩ := peak_angle_pair ha ha' hb hb'
  obtain ⟨heu,hx⟩ := peak_angle_word hs he.1.2 he.1.1 hu hc' hU
  obtain ⟨_,hD⟩ := peak_angle_word hr hid hcomm hv he' hV
  refine ⟨U,V,⟨hu,hu',heu,hv,hv',?_⟩,hx,hD⟩
  intro j
  apply hg
  have hp (i : Fin 2) : Commute (L j) (S i ⊗ₖ R i) := by
    obtain ⟨h1,h2,F,h3⟩ := hs i
    obtain ⟨h4,h5,H,h6⟩ := hr i
    apply layer_support_commute _ (hl j) (hk j i)
    · rw [← mul_kronecker_mul,h2,h5]
    · exact ⟨F ⊗ₖ H,by rw [← mul_kronecker_mul,h3,h6]⟩
    · rw [IsHermitian,conjTranspose_kronecker,h1.eq,h4.eq]
  rw [mul_kronecker_mul,mul_kronecker_mul,mul_kronecker_mul,mul_kronecker_mul]
  exact ((((Commute.mul_right (ht j) (hp 0)).mul_right (hp 1)).mul_right (hp 0)).mul_right (ht j))

end QuantumCommon
