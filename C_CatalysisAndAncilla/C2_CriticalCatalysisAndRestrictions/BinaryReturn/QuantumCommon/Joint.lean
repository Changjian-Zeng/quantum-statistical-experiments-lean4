import QuantumCommon.Core
import QuantumCommon.RankLift
import QuantumErasure.Coordinates

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
variable {ι α ο τ : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  [Fintype ο] [DecidableEq ο]

/-- One family of output matrices, with all cross terms of the input Gram preserved. -/
def GramFamily (k : ℕ) (A : Matrix ι α ℂ) (T : τ → Matrix α α ℂ)
    (Y : τ → Matrix ο ο ℂ) : Prop :=
  ∃ r : ℕ, ∃ B : Fin r → Matrix ο α ℂ,
    (∀ t, (B t).rank ≤ k) ∧
    (∑ t, (B t)ᴴ * B t) = Aᴴ * A ∧
    ∀ i, (∑ t, B t * T i * (B t)ᴴ) = Y i

/-- Simultaneous interpolation, even if the joint preparation has a kernel. -/
theorem gram_family_iff [Nonempty ο] (k : ℕ) (hk : 1 ≤ k)
    (A : Matrix ι α ℂ) (T : τ → Matrix α α ℂ) (Y : τ → Matrix ο ο ℂ) :
    RankExact k (fun i => A * T i * Aᴴ) Y ↔ GramFamily k A T Y := by
  constructor
  · rintro ⟨Φ,hb,h⟩
    refine ⟨Φ.krausLen,fun t => Φ.kraus t * A,
      fun t => (rank_mul_le_left _ _).trans (hb t), kraus_gram Φ A, fun i => ?_⟩
    rw [← kraus_outputs]
    exact h i
  · rintro ⟨r,B,hb,hg,hy⟩
    obtain ⟨Φ,hk',hw⟩ := rank_lift A r k B hk hb hg
    exact ⟨Φ,hk',fun i => (hw _).trans (hy i)⟩

/-- Horizontal concatenation with potentially different preparation widths.
The rank restriction is on each entire matrix, before taking its column blocks. -/
theorem joint_gram_iff [Nonempty ο] [Fintype τ] {δ : τ → Type} [∀ i, Fintype (δ i)]
    (k : ℕ) (hk : 1 ≤ k) (A : (i : τ) → Matrix ι (δ i) ℂ)
    (Y : τ → Matrix ο ο ℂ) :
    RankExact k (fun i => A i * (A i)ᴴ) Y ↔
      ∃ r : ℕ, ∃ B : Fin r → Matrix ο (Σ i, δ i) ℂ,
        (∀ t, (B t).rank ≤ k) ∧
        (∑ t, (B t)ᴴ * B t) = (assemble A)ᴴ * assemble A ∧
        ∀ i, (∑ t, columns (B t) i * (columns (B t) i)ᴴ) = Y i := by
  classical
  have h (i : τ) : columns (assemble A) i = A i := rfl
  simpa only [GramFamily, restrict_mask, h] using
    gram_family_iff k hk (assemble A) (mask (δ := δ)) Y

/-- No choice of support frames is required for the state version. -/
def StateGram [Fintype τ] (k : ℕ) (X : τ → Matrix ι ι ℂ) (Y : τ → Matrix ο ο ℂ) : Prop :=
  let A : (i : τ) → Matrix ι ι ℂ := fun i => CFC.sqrt (X i)
  ∃ r : ℕ, ∃ B : Fin r → Matrix ο (Σ _ : τ, ι) ℂ,
    (∀ t, (B t).rank ≤ k) ∧
    (∑ t, (B t)ᴴ * B t) = (assemble (δ := fun _ : τ => ι) A)ᴴ * assemble A ∧
    ∀ i, (∑ t, columns (B t) i * (columns (B t) i)ᴴ) = Y i

theorem state_gram_iff [Nonempty ο] [Fintype τ] (k : ℕ) (hk : 1 ≤ k)
    (X : τ → Matrix ι ι ℂ) (Y : τ → Matrix ο ο ℂ) (hx : ∀ i, (X i).PosSemidef) :
    RankExact k X Y ↔ StateGram k X Y := by
  simpa only [StateGram, QuantumErasure.prep_factor (hx _)] using
    joint_gram_iff (δ := fun _ : τ => ι) k hk (fun i => CFC.sqrt (X i)) Y

theorem exact_state_iff [Nonempty ο] [Fintype τ]
    (X : τ → Matrix ι ι ℂ) (Y : τ → Matrix ο ο ℂ) (hx : ∀ i, (X i).PosSemidef) :
    Exact X Y ↔ StateGram (Fintype.card ο) X Y :=
  (unrestricted_iff X Y).trans (state_gram_iff _ Fintype.card_pos X Y hx)

end QuantumCommon
