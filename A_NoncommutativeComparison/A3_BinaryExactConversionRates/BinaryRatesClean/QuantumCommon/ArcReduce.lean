import QuantumCommon.ArcTaylorOrbit
import QuantumCommon.ArcSlackShiftBlocks
import QuantumCommon.ArcAlphabet

/-! Truncate in a subspace containing all words, without requiring
the transition maps to preserve the whole ambient subspace. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert Module BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1500000

variable {σ : Type}

theorem arcReduce_linear {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (w : List σ → E) (T : σ → E →ₗ[ℂ] E) (hw : ∀ a l, w (a::l) = T a (w l))
    (U : Submodule ℂ E)
    {d : ℕ} (W : Submodule ℂ E) (hd : finrank ℂ W ≤ d) (hm : ∀ l, w l ∈ W)
    (he : ∀ l : List σ, l.length ≤ d → w l ∈ U)
    (l : List σ) : w l ∈ U := by
  let F := fun n : ℕ => Submodule.span ℂ {x | ∃ m : List σ, m.length ≤ n ∧ w m = x}
  have hf : Monotone F := by
    intro a b hab
    apply Submodule.span_mono
    rintro _ ⟨m,hm,rfl⟩
    exact ⟨m,hm.trans hab,rfl⟩
  have hstab : ∃ n ≤ d, F n = F (n+1) := by
    by_contra! h
    have hdim (k : ℕ) (hk : k ≤ d + 1) : k ≤ finrank ℂ (F k) := by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hs := lt_of_le_of_ne (hf (Nat.le_succ k)) (h k (by omega))
        exact (ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt hs)
    have hw' : F (d+1) ≤ W := by
      apply Submodule.span_le.mpr
      rintro _ ⟨l,_,rfl⟩
      exact hm l
    exact (Nat.not_succ_le_self d) ((hdim _ le_rfl).trans ((Submodule.finrank_mono hw').trans hd))
  obtain ⟨n,hn,hs⟩ := hstab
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

theorem arcReduce_index (A : σ → Sq I) (B : σ → Sq J) (U : Sq I) (V : Sq J)
    {d : ℕ} (S : Submodule ℂ (Sq I × Sq J)) (hd : finrank ℂ S ≤ d)
    (hm : ∀ l, (indexWord A l,indexWord B l) ∈ S)
    (he : ∀ l : List σ, l.length ≤ d →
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
  exact arcReduce_linear w T (fun _ _ => rfl) K S hd hm he l

def arcPoly (I J : Type) [Fintype I] [Fintype J] (q p : ℕ) :=
  (q+1)^(Fintype.card I^2) + (p+1)^(Fintype.card J^2)

def arcPolySpace (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (q p : ℕ) :
    Submodule ℂ (Sq (Fin q → I) × Sq (Fin p → J)) :=
  (arcOrbit I q).toSubalgebra.toSubmodule.prod (arcOrbit J p).toSubalgebra.toSubmodule

theorem arcPoly_dim (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (q p : ℕ) :
    finrank ℂ (arcPolySpace I J q p) ≤ arcPoly I J q p := by
  let F : arcPolySpace I J q p →ₗ[ℂ] ((arcOrbit I q).toSubalgebra.toSubmodule × (arcOrbit J p).toSubalgebra.toSubmodule) :=
    { toFun := fun x => (⟨x.val.1,x.property.1⟩,⟨x.val.2,x.property.2⟩)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Function.Injective F := by
    intro x y h
    apply Subtype.ext
    exact Prod.ext (congrArg (fun z => z.1.val) h) (congrArg (fun z => z.2.val) h)
  refine (LinearMap.finrank_le_finrank_of_injective hi).trans ?_
  rw [Module.finrank_prod]
  exact Nat.add_le_add (arcOrbit_finrank I q) (arcOrbit_finrank J p)

theorem arcPoly_word (hx : (X u).PosDef) (q : ℕ) (l : List (τ × ℤ)) :
    indexWord (arcRootLetter (fun i => tensorPowerMat (X i) q) u) l ∈ arcOrbit I q := by
  have e : indexWord (arcRootLetter (fun i => tensorPowerMat (X i) q) u) l =
      tensorPowerMat (indexWord (arcRootLetter X u) l) q := by
    induction l with
    | nil =>
      change 1 = tensorPowerMat (1 : Sq I) q
      rw [tensorPowerMat_one]
    | cons i l ih =>
      have h : arcRootLetter (fun j => tensorPowerMat (X j) q) u i =
          tensorPowerMat (arcRootLetter X u i) q := by
        simp only [arcRootLetter,arcRootShift,indexRelative,index_mpow_tensorPower hx,
          tensorPowerMat_mul]
      simp only [indexWord,List.map_cons,List.prod_cons,h] at ih ⊢
      rw [ih,tensorPowerMat_mul]

  rw [e]
  exact arcOrbit_tensor _ _

end QuantumCommon
