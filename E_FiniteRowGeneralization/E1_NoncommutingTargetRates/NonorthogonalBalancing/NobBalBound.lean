import NobBalSource

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D T I B : Type} [Fintype D] [DecidableEq D] [Fintype B]
  [DecidableEq B] {m g : ℕ}

theorem bal_rank_bound
    (tag : T → I) (P : I → Sq D) (Z : I → Sq ((Fin m → D) × B))
    (W : T → CPTPMap ((Fin m → D) × B) (Fin m → D))
    (hw : ∀ a, krausDegree g (W a).toCPMap)
    (hs : ∀ a k i, i ≠ tag a → Tens m (P i) * (W a).kraus k * Z i = (W a).kraus k * Z i) :
    ∃ V : T → Fin (Fintype.card B * slotCount m g (Fintype.card D)) →
        Matrix (Fin m → D) ((Fin m → D) × B) ℂ,
      (∀ a, ∑ k, (V a k)ᴴ * V a k = 1) ∧
      (∀ a k, slotDegree g (V a k)) ∧
      ∀ a k i, i ≠ tag a → Tens m (P i) * V a k * Z i = V a k * Z i := by
  choose V hV h using fun a => bal_compress (balSource m g P Z (tag a)) (W a).kraus
    (fun i => ⟨hw a i,hs a i⟩)
    ((bal_rank P Z (tag a)).trans (Nat.mul_le_mul_left _ (degree_finrank D m g)))
  exact ⟨V,fun a => (hV a).trans (W a).trace_preserving,
    fun a k => (h a k).1,fun a k => (h a k).2⟩

theorem bal_slot_pos (m g d : ℕ) : 0 < slotCount m g d := by
  have h := Finset.single_le_sum (s := range (g+1))
    (f := fun j => m.choose j * d^(2*j)) (fun _ _ => Nat.zero_le _) (a := 0)
    (by simp)
  unfold slotCount
  exact lt_of_lt_of_le (by simp) h

theorem bal_mask_pos (m g : ℕ) : 0 < maskCount m g := by
  rw [← mask_card]
  exact Fintype.card_pos_iff.mpr ⟨⟨∅,by simp⟩⟩

theorem bal_col_norm {X Y K : Type} [Fintype X] [Fintype Y] [Fintype K] [DecidableEq X]
    (V : K → Matrix Y X ℂ) (h : ∑ k, (V k)ᴴ * V k = 1) (j : K) :
    ‖V j‖ ≤ 1 := by
  have p (i : K) := posSemidef_conjTranspose_mul_self (V i)
  have hN := (CStarAlgebra.norm_le_one_iff_of_nonneg _ (p j).nonneg).mpr
    ((Finset.single_le_sum (f := fun i => (V i)ᴴ * V i)
      (fun i _ => (p i).nonneg) (mem_univ j)).trans h.le)
  rw [l2_opNorm_conjTranspose_mul_self] at hN
  nlinarith

end NonorthogonalBalancing
