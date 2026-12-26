import QuantumCommon.ArcRootWordGraph

/-! A simultaneous length bound for weighted traces of ordered words.
The alphabet need not be finite. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert Module
set_option maxHeartbeats 700000

theorem arcTaylorCut_stable {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (F : ℕ → Submodule ℂ E) (hf : Monotone F) :
    ∃ n ≤ finrank ℂ E, F n = F (n+1) := by
  by_contra! h
  have hh (k : ℕ) (hk : k ≤ finrank ℂ E + 1) : k ≤ finrank ℂ (F k) := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hs := lt_of_le_of_ne (hf (Nat.le_succ k)) (h k (by omega))
      exact (ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt hs)
  have hl := (hh _ le_rfl).trans (Submodule.finrank_le _)
  exact (Nat.not_succ_le_self _) hl

variable {σ : Type}

theorem arcTaylorCut_linear {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (w : List σ → E) (T : σ → E →ₗ[ℂ] E) (hw : ∀ a l, w (a::l) = T a (w l))
    (U : Submodule ℂ E) (he : ∀ l : List σ, l.length ≤ finrank ℂ E → w l ∈ U)
    (l : List σ) : w l ∈ U := by
  let F := fun n : ℕ => Submodule.span ℂ {x | ∃ m : List σ, m.length ≤ n ∧ w m = x}
  have hf : Monotone F := by
    intro a b hab
    apply Submodule.span_mono
    rintro _ ⟨m,hm,rfl⟩
    exact ⟨m,hm.trans hab,rfl⟩
  obtain ⟨n,hn,hs⟩ := arcTaylorCut_stable F hf
  have hu : F n ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨m,hm,rfl⟩
    exact he m (hm.trans hn)
  have ht (a : σ) : F n ≤ (F n).comap (T a) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨m,hm,rfl⟩
    change T a (w m) ∈ F n
    rw [← hw,hs]
    exact Submodule.subset_span ⟨a::m,by simpa using hm,rfl⟩
  apply hu
  induction l with
  | nil => exact Submodule.subset_span ⟨[],Nat.zero_le _,rfl⟩
  | cons a l ih =>
    rw [hw]
    exact ht a ih

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {X : τ → Sq I} {Y : τ → Sq J} {u : τ}

theorem arcTaylorCut_index (A : σ → Sq I) (B : σ → Sq J) (U : Sq I) (V : Sq J)
    (he : ∀ l : List σ, l.length ≤ Fintype.card I ^ 2 + Fintype.card J ^ 2 →
      (indexWord A l * U).trace = (indexWord B l * V).trace) (l : List σ) :
    (indexWord A l * U).trace = (indexWord B l * V).trace := by
  let w := fun l => (indexWord A l,indexWord B l)
  let T : σ → Sq I × Sq J →ₗ[ℂ] Sq I × Sq J := fun a =>
    { toFun := fun p => (A a * p.1,B a * p.2)
      map_add' := by intros; simp only [Prod.fst_add,Prod.snd_add,Matrix.mul_add]; rfl
      map_smul' := by intros; simp only [Prod.smul_fst,Prod.smul_snd,Matrix.mul_smul]; rfl }
  let K : Submodule ℂ (Sq I × Sq J) :=
    { carrier := {p | (p.1 * U).trace = (p.2 * V).trace}
      zero_mem' := by simp
      add_mem' := by
        intro p q hp hq
        simp only [Set.mem_ofPred_eq] at hp hq ⊢
        rw [Prod.fst_add,Prod.snd_add,Matrix.add_mul,Matrix.add_mul,trace_add,trace_add,hp,hq]
      smul_mem' := by
        intro c p hp
        simp only [Set.mem_ofPred_eq] at hp ⊢
        rw [Prod.smul_fst,Prod.smul_snd,Matrix.smul_mul,Matrix.smul_mul,trace_smul,trace_smul,hp] }
  have hd : finrank ℂ (Sq I × Sq J) = Fintype.card I ^ 2 + Fintype.card J ^ 2 := by
    simp [Sq,Module.finrank_matrix,sq]
  exact arcTaylorCut_linear w T (fun _ _ => rfl) K
    (fun m hm => he m (hm.trans hd.le)) l

theorem arcTaylorCut_shifted
    (he : ∀ l : List (τ × ℤ), l.length ≤ Fintype.card I ^ 2 + Fintype.card J ^ 2 →
      arcRootShifted X u l = arcRootShifted Y u l) (l : List (τ × ℤ)) :
    arcRootShifted X u l = arcRootShifted Y u l :=
  arcTaylorCut_index (arcRootLetter X u) (arcRootLetter Y u) (X u) (Y u) he l

end QuantumCommon
