import CircleRigidity

/-! An ancillary input independent of the row can be prepared locally.
Even an arbitrary product output in a different ancillary space gives
no advantage in this case. -/
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1200000

variable {I G D L τ : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype D] [DecidableEq D] [Fintype L] [DecidableEq L]

theorem binOne_attach (X : τ → Sq I) :
    Exact X (fun i => X i ⊗ₖ (1 : Sq Unit)) := by
  let e : I × Unit ≃ I := ⟨Prod.fst, fun i => (i,()), by rintro ⟨i,⟨⟩⟩; rfl, fun _ => rfl⟩
  obtain ⟨T,hT⟩ := (common_relabel_iff (Equiv.refl I) e X X).mp (exact_id X)
  refine ⟨T,fun i => ?_⟩
  have hi : T.apply (X i) = (X i).submatrix e e := hT i
  rw [hi]
  ext ⟨a,⟨⟩⟩ ⟨b,⟨⟩⟩ : 1
  simp [e, kroneckerMap_apply]

theorem binOne_constant {X : τ → Sq I} {Y : τ → Sq G} {C : Sq D} {F : τ → Sq L}
    (hc : IsQuantumState C) (hf : ∀ i, IsQuantumState (F i))
    (h : Exact (fun i => X i ⊗ₖ C) (fun i => Y i ⊗ₖ F i)) : Exact X Y := by
  obtain ⟨T,hT⟩ := constant_state_channel Unit C hc
  have hp : Exact (fun _ : τ => (1 : Sq Unit)) (fun _ => C) :=
    ⟨T,fun i => by rw [hT]; simp⟩
  exact exact_trans (binOne_attach X) (exact_trans (exact_kron (exact_id X) hp)
    (exact_trans h (exact_drop Y F (fun i => (hf i).2))))

variable {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {C : Fin 2 → Sq D} {F : Fin 2 → Sq L}

theorem binOne_remove [Subsingleton D] (hc : ∀ i, IsQuantumState (C i))
    (hf : ∀ i, IsQuantumState (F i))
    (h : Exact (fun i => X i ⊗ₖ C i) (fun i => Y i ⊗ₖ F i)) : Exact X Y := by
  have he (i : Fin 2) : C i = C 0 := by
    ext a b : 1
    have ht (A : Sq D) : A.trace = A a b := by
      have hab : b = a := Subsingleton.elim _ _
      subst b
      have huniv : (Finset.univ : Finset D) = {a} := by
        ext j
        simp [Subsingleton.elim j a]
      rw [Matrix.trace, huniv]
      simp
    exact (ht (C i)).symm.trans (((hc i).2.trans (hc 0).2.symm).trans (ht (C 0)))
  simp only [he] at h
  exact binOne_constant (hc 0) hf h

theorem binOne_card (hc : ∀ i, IsQuantumState (C i)) (hf : ∀ i, IsQuantumState (F i))
    (hno : ¬ Exact X Y)
    (h : Exact (fun i => X i ⊗ₖ C i) (fun i => Y i ⊗ₖ F i)) :
    2 ≤ Fintype.card D := by
  apply Fintype.one_lt_card_iff.mpr
  by_contra! hu
  let inst : Subsingleton D := ⟨hu⟩
  exact hno (binOne_remove hc hf h)

end QuantumCommon
