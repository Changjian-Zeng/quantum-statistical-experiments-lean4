import QuantumCommon.PairedShort

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {τ : Type} [Fintype τ] [DecidableEq τ]

variable {X S : Fin 2 → Matrix ι ι ℂ} {U F : Fin 2 → Matrix ι τ ℂ}
    {A : Matrix ι ι ℂ}

/-- Coordinates for both rows at the largest support overlap.
Only the first frame is isometric. -/
def lossFrame (X S : Fin 2 → Matrix ι ι ℂ) (U F : Fin 2 → Matrix ι τ ℂ)
    (c : ℂ) (A : Matrix ι ι ℂ) : Prop :=
  layerSupport X S ∧ (∀ i, X i * F i = U i) ∧ (U 0)ᴴ * U 0 = 1 ∧ S 1 * U 0 = U 1 ∧
    c ≠ 0 ∧ S 0 * S 1 * S 0 = c • A ∧ capturesTop A (U 0 * (U 0)ᴴ) ∧ A * U 0 = U 0

theorem loss_support (h : lossFrame X S U F c A) (i : Fin 2) : S i * U i = U i := by
  rw [← h.2.1 i, ← Matrix.mul_assoc, (h.1 i).2.1]

theorem loss_gram (h : lossFrame X S U F c A) :
    (U 0)ᴴ * U 1 = c • (1 : Matrix τ τ ℂ) ∧
    (U 1)ᴴ * U 1 = c • (1 : Matrix τ τ ℂ) := by
  have hs := loss_support h
  obtain ⟨hr,_,hu,ht,_,hg,_,he⟩ := h
  have h0 : (U 0)ᴴ * S 0 = (U 0)ᴴ := by
    simpa only [conjTranspose_mul,(hr 0).1.eq] using congrArg Matrix.conjTranspose (hs 0)
  have hm : S 0 * U 1 = c • U 0 := by
    have hj : S 0 * S 1 * S 0 * U 0 = c • U 0 := by rw [hg,Matrix.smul_mul,he]
    rwa [Matrix.mul_assoc,hs,Matrix.mul_assoc,ht] at hj
  have hx : (U 0)ᴴ * U 1 = c • (1 : Matrix τ τ ℂ) := by
    calc
      _ = (U 0)ᴴ * S 0 * U 1 := by rw [h0]
      _ = c • (1 : Matrix τ τ ℂ) := by rw [Matrix.mul_assoc,hm,Matrix.mul_smul,hu]
  refine ⟨hx,?_⟩
  calc
    _ = (S 1 * U 0)ᴴ * U 1 := by rw [ht]
    _ = _ := by rw [conjTranspose_mul,(hr 1).1.eq,Matrix.mul_assoc,hs,hx]

theorem loss_positive [Nonempty τ] (h : lossFrame X S U F c A) : 0 < c := by
  have hp := posSemidef_conjTranspose_mul_self (U 1)
  rw [(loss_gram h).2] at hp
  obtain ⟨t⟩ := ‹Nonempty τ›
  have hv : 0 ≤ (c • (1 : Matrix τ τ ℂ)) t t := hp.diag_nonneg
  have hc : 0 ≤ c := by simpa using hv
  exact lt_of_le_of_ne hc h.2.2.2.2.1.symm

theorem loss_frame_inj (h : lossFrame X S U F c A) (i : Fin 2) :
    ∀ x, U i *ᵥ x = 0 → x = 0 := by
  intro x hx
  have hh : ((U i)ᴴ * U i) *ᵥ x = 0 := by rw [← mulVec_mulVec,hx,mulVec_zero]
  fin_cases i
  · change ((U 0)ᴴ * U 0) *ᵥ x = 0 at hh
    rwa [h.2.2.1,one_mulVec] at hh
  · change ((U 1)ᴴ * U 1) *ᵥ x = 0 at hh
    rw [(loss_gram h).2,smul_mulVec,one_mulVec] at hh
    exact (smul_eq_zero.mp hh).resolve_left h.2.2.2.2.1

theorem loss_top_le (h : lossFrame X S U F c A) (hc : 0 < c) :
    S 0 * S 1 * S 0 ≤ c • (1 : Matrix ι ι ℂ) := by
  obtain ⟨_,_,_,_,_,hg,hb,_⟩ := h
  rw [hg,← sub_nonneg,← smul_sub]
  exact (hb.2.1.smul hc.le).nonneg

theorem loss_frame_exists [NeZero d] {D : Fin 2 → Matrix (Fin d) (Fin d) ℂ}
    (hd : ∀ i, (D i).PosSemidef) (hn : D 0 * D 1 ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ R U H c B, lossFrame (τ := Fin m) D R U H c B :=
  pair_auxiliary D hd hn |>.elim fun m h =>
    let ⟨hm,U,H,R,c,B,hr⟩ := h
    ⟨m,hm,R,U,H,c,B,hr⟩

end QuantumCommon
