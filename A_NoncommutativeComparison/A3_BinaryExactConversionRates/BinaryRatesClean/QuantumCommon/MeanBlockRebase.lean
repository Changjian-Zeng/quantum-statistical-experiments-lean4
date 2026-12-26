import QuantumCommon.MeanDualMetric
import QuantumCommon.OrderSource
import QuantumCommon.OrderReduce

/-! Replacing a nonorthogonal auxiliary family by rows inside its
anchor support. The replacement depends only on the auxiliary family.
It works simultaneously for every exact forward channel with a faithful
input reference, in all finite dimensions and at all word lengths. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 1700000

variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem mean_rebase_aux {K L : Sq κ} (hk : K.PosSemidef) (hl : L.PosSemidef) (hne : K*L ≠ 0) :
    ∃ V : Sq κ, IsQuantumState V ∧ supportedIn V K ∧
      ∀ {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
        {R X : Sq I} {S Y : Sq J} (T : CPTPMap (I × κ) (J × κ)),
        R.PosDef → S.PosSemidef → IsQuantumState X → IsQuantumState Y →
        T.apply (R ⊗ₖ K) = S ⊗ₖ K → T.apply (X ⊗ₖ L) = Y ⊗ₖ L →
        T.apply (X ⊗ₖ V) = Y ⊗ₖ V := by
  obtain ⟨W,hw,hn,hwk,gw⟩ := uniform_right hk hl hne
  have ht := domain_trace_pos hw hn
  obtain ⟨V,hv,ev⟩ := order_normalize hw ht rfl
  have hvw : supportedIn V W :=
    domain_of_scaled ht (by rw [ev,sub_self]; exact PosSemidef.zero)
  refine ⟨V,hv,domain_trans hvw hwk,?_⟩
  intro I J f d f' d' R X S Y T hr hs hx hy hT hL
  obtain ⟨x,hex,hxR⟩ := mean_psd_scale hr hx.1
  let Φ : PositiveTP (I × κ) (J × κ) :=
    ⟨T.toLinearMap,fun _ h => T.apply_posSemidef h,T.apply_trace⟩
  let P : PositiveTP κ (I × κ) := prepend_state X hx
  let D : PositiveTP κ (J × κ) :=
    ⟨Φ.act.comp P.act, fun U hU => Φ.positive _ (P.positive U hU),
      fun U => (Φ.trace_eq _).trans (P.trace_eq U)⟩
  have hA : (S ⊗ₖ K - (x:ℂ) • D.act K).PosSemidef :=
    common_push hx Φ hT hk hxR
  have hB : (Y ⊗ₖ L - ((1:ℝ):ℂ) • D.act L).PosSemidef := by
    rw [Complex.ofReal_one,one_smul,show D.act L = Y ⊗ₖ L from hL,sub_self]
    exact PosSemidef.zero
  have g := gw D hs hy.1 hex zero_lt_one hA hB
  rw [Complex.ofReal_one,one_smul] at g
  have eq : Y ⊗ₖ W = D.act W := sub_eq_zero.mp (g.trace_eq_zero_iff.mp (by
    rw [trace_sub,trace_kronecker,hy.2,one_mul,D.trace_eq,sub_self]))
  have e : Y ⊗ₖ ((W.trace.re:ℂ) • V) = (W.trace.re:ℂ) • (Y ⊗ₖ V) :=
    (prepend_state Y hy (κ := κ)).act.map_smul _ _
  rw [← ev,e,map_smul] at eq
  exact (smul_right_injective _ (show (W.trace.re:ℂ) ≠ 0 by exact_mod_cast ht.ne') eq).symm

variable {τ : Type} {K : τ → Sq κ}

theorem mean_rebase_uniform (i : τ) (hk : ∀ j, IsQuantumState (K j)) (hne : ∀ j, K i * K j ≠ 0) :
    ∃ V : τ → Sq κ, (∀ j, IsQuantumState (V j)) ∧ V i = K i ∧
      (∀ j, supportedIn (V j) (K i)) ∧
      ∀ {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
        {X : τ → Sq I} {Y : τ → Sq J} (T : CPTPMap (I × κ) (J × κ)),
        (X i).PosDef → (∀ j, IsQuantumState (X j)) → (∀ j, IsQuantumState (Y j)) →
        (∀ j, T.apply (X j ⊗ₖ K j) = Y j ⊗ₖ K j) →
        ∀ j, T.apply (X j ⊗ₖ V j) = Y j ⊗ₖ V j := by
  classical
  choose W hw hs hg using fun j => mean_rebase_aux (hk i).1 (hk j).1 (hne j)
  let V := fun j => if j = i then K i else W j
  refine ⟨V,?_,by simp [V],?_,?_⟩
  · intro j
    unfold V
    split
    · exact hk i
    · exact hw j
  · intro j
    unfold V
    split
    · exact domain_of_le (by rw [sub_self]; exact PosSemidef.zero)
    · exact hs j
  · intro I J f d f' d' X Y T hr hx hy hT j
    unfold V
    split
    · next h => subst j; exact hT i
    · exact hg j T hr (hy i).1 (hx j) (hy j) (hT i) (hT j)

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J} {n m : ℕ}

theorem mean_rebase_map (i : τ) (hr : (X i).PosDef)
    (hx : ∀ j, IsQuantumState (X j)) (hy : ∀ j, IsQuantumState (Y j))
    (hk : ∀ j, IsQuantumState (K j)) (hne : ∀ j, K i * K j ≠ 0)
    (T : CPTPMap (I × κ) (J × κ)) (hT : ∀ j, T.apply (X j ⊗ₖ K j) = Y j ⊗ₖ K j) :
    ∃ V : τ → Sq κ, (∀ j, IsQuantumState (V j)) ∧ V i = K i ∧
      (∀ j, supportedIn (V j) (K i)) ∧ ∀ j, T.apply (X j ⊗ₖ V j) = Y j ⊗ₖ V j := by
  obtain ⟨V,hv,he,hs,g⟩ := mean_rebase_uniform i hk hne
  exact ⟨V,hv,he,hs,g T hr hx hy hT⟩

theorem mean_rebase_fixed (i : τ) (hr : (X i).PosDef)
    (hx : ∀ j, IsQuantumState (X j)) (hy : ∀ j, IsQuantumState (Y j))
    (hk : ∀ j, IsQuantumState (K j)) (hne : ∀ j, K i * K j ≠ 0)
    (h : fixedBlocks X Y K n m) :
    ∃ V : τ → Sq κ, (∀ j, IsQuantumState (V j)) ∧ V i = K i ∧
      (∀ j, supportedIn (V j) (K i)) ∧ fixedBlocks X Y V n m := by
  obtain ⟨T,hT⟩ := h
  obtain ⟨V,hv,he,hs,g⟩ := mean_rebase_uniform i hk hne
  exact ⟨V,hv,he,hs,T,g (X:=fun j => tensorPowerMat (X j) n)
    (Y:=fun j => tensorPowerMat (Y j) m) T (tensorPowerMat_posDef hr n)
    (fun j => tensorPowerMat_isQuantumState (hx j) n)
    (fun j => tensorPowerMat_isQuantumState (hy j) m) hT⟩

end QuantumCommon