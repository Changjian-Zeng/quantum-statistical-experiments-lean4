import QuantumCommon.IndexEntireFrameSupport
import QuantumCommon.IndexCovered
import QuantumCommon.OrderReduce

/-! Shorting the auxiliary rows to their common support preserves every
channel whose input experiment has a single support. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {K τ : Type} [Fintype K] [DecidableEq K]
    {D : τ → Sq K} {A B M : Sq K}

/-- A substitution can be tested simultaneously on all dimensions and channels. -/
def indexSubstitute (D : τ → Sq K) (i : τ) (M : Sq K) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] {X : τ → Sq I} {Y : τ → Sq J},
    (∀ t, IsQuantumState (X t)) → (∀ t, IsQuantumState (Y t)) →
    (∀ t, supportedIn (X i) (X t)) →
    ∀ T : PositiveTP (I × K) (J × K),
      (∀ t, T.act (X t ⊗ₖ D t) = Y t ⊗ₖ D t) → T.act (X i ⊗ₖ M) = Y i ⊗ₖ M

theorem index_short_domain (ha : A.PosSemidef) (hb : B.PosSemidef) (hm : M.PosSemidef)
    (haM : (A - M).PosSemidef) (hbM : supportedIn M B)
    (he : M.trace.re = commonProfile A B 0)
    {C : Sq K} (hc : C.PosSemidef) (hA : supportedIn C A) (hB : supportedIn C B) :
    supportedIn C M := by
  obtain ⟨t,ht⟩ := hA
  have h : (A - tiltRow C (-t)).PosSemidef := by
    have e := ht.smul (show (0:ℂ) ≤ (Real.exp (-t) : ℂ) by exact_mod_cast (Real.exp_pos _).le)
    rwa [tiltRow,smul_sub,smul_smul,← Complex.ofReal_mul,← Real.exp_add,neg_add_cancel,
      Real.exp_zero,Complex.ofReal_one,one_smul] at e
  exact domain_of_scaled (Real.exp_pos (-t))
    (short_dominates ha hb hm haM hbM he (tiltRow_psd hc (-t)) h
      (domain_scale (Real.exp_pos (-t)) hB))

theorem index_substitute_short {i : τ} (j : τ) (hd : ∀ t, IsQuantumState (D t))
    (ha : A.PosSemidef) (hA : indexSubstitute D i A)
    (hm : M.PosSemidef) (haM : (A - M).PosSemidef) (hbM : supportedIn M (D j))
    (he : M.trace.re = commonProfile A (D j) 0) : indexSubstitute D i M := by
  classical
  intro I J _ _ X Y hx hy hs T hT
  have h : (Y i ⊗ₖ A - T.act (X i ⊗ₖ M)).PosSemidef := by
    rw [← hA hx hy hs T hT, ← map_sub]
    apply T.positive
    have e : X i ⊗ₖ A - X i ⊗ₖ M = X i ⊗ₖ (A-M) := by
      ext ⟨u,v⟩ ⟨r,s⟩
      exact (mul_sub (X i u r) (A v s) (M v s)).symm
    rw [e]
    exact (hx i).1.kronecker haM
  have hr : supportedIn (T.act (X i ⊗ₖ M)) (Y j ⊗ₖ D j) := by
    rw [← hT j]
    exact domain_map T (domain_tensor (hx i).1 (hd j).1 (hs j) hbM)
  have hr' := domain_trans hr (domain_tensor (hy j).1 (hd j).1 (domain_one (hy j).1)
    (domain_of_le (by rw [sub_self]; exact PosSemidef.zero)))
  apply Eq.symm
  apply short_eq_of_order (short_aux_bound (hy i).1 ha (hd j).1 hm haM hbM he
    (T.positive _ ((hx i).1.kronecker hm)) h hr')
  rw [T.trace_eq,trace_kronecker,trace_kronecker,(hx i).2,(hy i).2]

theorem index_substitute_intersect (i : τ) (hd : ∀ t, IsQuantumState (D t)) (s : Finset τ) :
    ∃ A : Sq K, A.PosSemidef ∧ indexSubstitute D i A ∧
      supportedIn A (D i) ∧ (∀ j ∈ s, supportedIn A (D j)) ∧
      ∀ C : Sq K, C.PosSemidef → supportedIn C (D i) →
        (∀ j ∈ s, supportedIn C (D j)) → supportedIn C A := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨D i,(hd i).1,?_,domain_of_le (by rw [sub_self]; exact PosSemidef.zero),?_,
      fun _ _ h _ => h⟩
    · intro I J _ _ X Y _ _ _ T hT
      exact hT i
    · simp
  | @insert j s _ ih =>
    obtain ⟨A,ha,hA,hAi,hs,hg⟩ := ih
    obtain ⟨M,hm,hAM,_,hjM,he,_⟩ := profile_zero_short ha (hd j).1
    refine ⟨M,hm,index_substitute_short j hd ha hA hm hAM hjM he,
      domain_trans (domain_of_le hAM) hAi,?_,?_⟩
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hjM
      · exact domain_trans (domain_of_le hAM) (hs k hk)
    · intro C hc hCi hCs
      exact index_short_domain ha (hd j).1 hm hAM hjM he hc
        (hg C hc hCi (fun k hk => hCs k (Finset.mem_insert_of_mem hk)))
        (hCs j (Finset.mem_insert_self _ _))

end QuantumCommon
