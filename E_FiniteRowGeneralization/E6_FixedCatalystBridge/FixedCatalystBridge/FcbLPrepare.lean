import FcbLFibers

namespace FixedCatalystBridge
open Matrix Finset QuantumCommon BlockDiagMemory QCert CriticalBlockStructure CatalyticStructure
open scoped MatrixOrder ComplexOrder Kronecker

variable {a : ℕ} {D : Fin a → Type} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]

variable {T I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem finite_blend (ha : 0 < a) (X : T → Sq I) (A : Fin a → T → Sq J)
    (h : ∀ j, Exact X (A j)) :
    Exact X (fun i => ((1 / (a : ℝ) : ℝ) : ℂ) • ∑ j, A j i) := by
  have cv : Convex ℝ {Z : T → Sq J | Exact X Z} := by
    rintro Y ⟨Φ,q⟩ Z ⟨Ψ,r⟩ s t _hs ht eq
    refine ⟨CPTPMap.convexComb Φ Ψ t ht (by linarith), fun i => ?_⟩
    rw [CPTPMap.convexComb_apply, q, r, show 1-t = s by linarith]
    rfl
  let w : Fin a → ℝ := fun _ => 1 / (a : ℝ)
  have pos : ∀ j ∈ Finset.univ, 0 ≤ w j := fun _ _ => by unfold w; positivity
  have e : ∑ j, w j = 1 := by
    simp [w, (Nat.cast_ne_zero.mpr ha.ne' : (a : ℝ) ≠ 0)]
  have t : Exact X (∑ j, w j • A j) := cv.sum_mem pos e (fun j _ => h j)
  have eq : (∑ j, w j • A j) = (fun i => ((1 / (a : ℝ) : ℝ) : ℂ) • ∑ j, A j i) := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, w, ← Finset.smul_sum]
    rfl
  rwa [eq] at t

theorem fiber_prepare (ha : 0 < a) (X : T → Sq I) (A : ∀ j, T → Sq (D j))
    (h : ∀ j, Exact X (A j)) :
    Exact X (fun i => ((1 / (a : ℝ) : ℝ) : ℂ) • fiberSum (fun j => A j i)) := by
  refine finite_blend ha X (fun j i =>
    insertCol (δ := D) j * A j i * (insertCol (δ := D) j)ᴴ) (fun j => ?_)
  obtain ⟨Φ, q⟩ := mean_push_channel _ (fiber_gram D j)
  exact exact_trans (h j) ⟨Φ, fun i => q _⟩

end FixedCatalystBridge
