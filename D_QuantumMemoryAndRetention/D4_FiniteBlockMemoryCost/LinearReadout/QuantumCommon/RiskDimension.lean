import QuantumCommon.TaskConclusion

/-! A larger memory preserves every exact finite readout at the same copy count. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder

variable {k d n : ℕ}

theorem risk_pad_dimension (hd : k ≤ d) :
    ∃ V : Matrix (Fin d) (Fin k) ℂ, Vᴴ * V = 1 ∧
      ∀ (I : Type) [Fintype I] [Nonempty I] (M : I → Matrix (Fin k) (Fin k) ℂ),
        (∀ i, (M i).PosSemidef) → (∑ i, M i = 1) →
        ∃ N : I → Matrix (Fin d) (Fin d) ℂ, (∀ i, (N i).PosSemidef) ∧ (∑ i, N i = 1) ∧
          ∀ (R : Matrix (Fin k) (Fin k) ℂ) i, testRow N (V * R * Vᴴ) i = testRow M R i :=
  ⟨padMatrix (Fin.castLEEmb hd), pad_isometry _, risk_pad_measure (pad_isometry _)⟩

variable {T F : Type} {Z : T → Type} [∀ t, Fintype (Z t)] [Fintype F] [DecidableEq F]
    {P Q : Matrix F F ℂ} {X Y : (t : T) → Z t → ℝ}

theorem risk_record_dimension (hk : 0 < k) (hd : k ≤ d) (h : taskRecord P Q k X Y) :
    taskRecord P Q d X Y := by
  obtain ⟨J,inst,A,ha,hm⟩ := h
  obtain ⟨V,hv,hp⟩ := risk_pad_dimension hd
  refine ⟨J,inst,fun j => V * A j,risk_pad_gram hv A ha,?_⟩
  intro t
  obtain ⟨M,hM,hs,hx,hy⟩ := hm t
  have hl (j : J) : ∃ N : Z t → Matrix (Fin d) (Fin d) ℂ,
      (∀ i, (N i).PosSemidef) ∧ (∑ i, N i = 1) ∧
      ∀ (R : Matrix (Fin k) (Fin k) ℂ) i, testRow N (V * R * Vᴴ) i = testRow (M j) R i := by
    have : Nonempty (Z t) := by
      by_contra h0
      have : IsEmpty (Z t) := not_nonempty_iff.mp h0
      have hz := congrArg (fun B : Matrix (Fin k) (Fin k) ℂ => B ⟨0,hk⟩ ⟨0,hk⟩) (hs j)
      simp at hz
    exact hp (Z t) (M j) (hM j) (hs j)
  choose N hN hr he using hl
  have ht (R : Matrix F F ℂ) : recordLaw (fun j => V * A j) R N = recordLaw A R M := by
    funext i
    unfold recordLaw
    refine Finset.sum_congr rfl fun j _ => ?_
    simpa only [conjTranspose_mul, Matrix.mul_assoc] using he j (A j * R * (A j)ᴴ) i
  exact ⟨N,hN,hr,(ht P).trans hx,(ht Q).trans hy⟩

theorem cp_copies_mono (hk : 0 < k) (hd : k ≤ d) (h : cpCopies P Q k X Y n) :
    cpCopies P Q d X Y n := by
  unfold cpCopies at h ⊢
  exact cp_task_iff.mpr (risk_record_dimension hk hd (cp_task_iff.mp h))

end QuantumCommon
