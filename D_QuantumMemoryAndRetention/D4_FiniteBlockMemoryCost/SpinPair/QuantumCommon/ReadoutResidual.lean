import QuantumCommon.ReadoutPivot
import QuantumCommon.ReadoutStep
import QuantumCommon.ReadoutConverse

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

open Real
open scoped Classical

variable {F J : Type} [Fintype F] {R : Matrix F F ℂ}

/-- The residual may be singular. Each step annihilates a new column and
preserves every forbidden pairing. -/
theorem readout_eliminate (x : ℕ → F → ℂ) (y : J → F → ℂ) (W : ℕ → J → Prop)
    (hd : ∀ i p j, i ≤ p → W p j → W i j) (hr : R.PosSemidef)
    (hz : ∀ p j, W p j → star (x p) ⬝ᵥ (R *ᵥ y j) = 0) (d : ℕ) :
    ∃ (S : Matrix F F ℂ) (w : ℕ → F → ℂ), S.PosSemidef ∧
      (∀ p, p < d → S *ᵥ x p = 0) ∧
      (∀ p j, W p j → star (x p) ⬝ᵥ (S *ᵥ y j) = 0) ∧
      (∀ i, i < d → ∀ p, p < i → star (w i) ⬝ᵥ x p = 0) ∧
      (∀ i, i < d → ∀ j, W i j → star (w i) ⬝ᵥ y j = 0) ∧
      R = S + ∑ i ∈ Finset.range d, vecProj (w i) := by
  induction d with
  | zero => exact ⟨R,0,hr,by simp,hz,by simp,by simp,by simp⟩
  | succ d ih =>
    obtain ⟨S,w,hs,hp,hz',hx,hy,he⟩ := ih
    obtain ⟨v,hv,ht,hw⟩ := readout_pivot hs (x d)
    obtain ⟨hx',hy',hp',hz''⟩ := readout_step x y W hd d hs hp hz' hw ht
    let w' := fun i => if i = d then v else w i
    refine ⟨_,w',hv,hp',hz'',?_,?_,?_⟩
    · intro i hi
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|h
      · simpa [w'] using hx'
      · simpa [w', h.ne] using hx i h
    · intro i hi
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|h
      · simpa [w'] using hy'
      · simpa [w', h.ne] using hy i h
    · have hsum : (∑ i ∈ Finset.range d, vecProj (w' i)) =
          ∑ i ∈ Finset.range d, vecProj (w i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp [w',(Finset.mem_range.mp hi).ne]
      rw [Finset.sum_range_succ,hsum,show w' d = v by simp [w'], he]
      abel

/-- A triangular rank-one decomposition is equivalent to the prescribed
vanishing entries whenever the first columns determine every linear map. -/
theorem readout_residual (x : ℕ → F → ℂ) (y : J → F → ℂ) (W : ℕ → J → Prop)
    (hd : ∀ i p j, i ≤ p → W p j → W i j) (d : ℕ)
    (hspan : ∀ T : Matrix F F ℂ, (∀ p, p < d → T *ᵥ x p = 0) → T = 0)
    (hr : R.PosSemidef) :
    (∀ p j, W p j → star (x p) ⬝ᵥ (R *ᵥ y j) = 0) ↔
      ∃ w : ℕ → F → ℂ, (∀ i, i < d → ∀ p, p < i → star (w i) ⬝ᵥ x p = 0) ∧
        (∀ i, i < d → ∀ j, W i j → star (w i) ⬝ᵥ y j = 0) ∧
        R = ∑ i ∈ Finset.range d, vecProj (w i) := by
  constructor
  · intro h
    obtain ⟨S,w,_,hp,_,hx,hy,he⟩ := readout_eliminate x y W hd hr h d
    rw [hspan S hp,zero_add] at he
    exact ⟨w,hx,hy,he⟩
  · rintro ⟨w,hx,hy,rfl⟩
    exact readout_converse x y W hd d w hx hy

theorem readout_frame [DecidableEq F] (x : ℕ → F → ℂ) (y : J → F → ℂ)
    (W : ℕ → J → Prop) (hd : ∀ i p j, i ≤ p → W p j → W i j) (d : ℕ)
    (hf : ∑ p ∈ Finset.range d, vecProj (x p) = 1) (hr : R.PosSemidef)
    (hz : ∀ p j, W p j → star (x p) ⬝ᵥ (R *ᵥ y j) = 0) :
    ∃ w : ℕ → F → ℂ, (∀ i, i < d → ∀ p, p < i → star (w i) ⬝ᵥ x p = 0) ∧
      (∀ i, i < d → ∀ j, W i j → star (w i) ⬝ᵥ y j = 0) ∧
      R = ∑ i ∈ Finset.range d, vecProj (w i) :=
  (readout_residual x y W hd d (readout_zero_of_frame x d hf) hr).mp hz

end QuantumCommon
