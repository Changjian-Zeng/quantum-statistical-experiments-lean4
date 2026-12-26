import QuantumCommon.IndexBasic
import QuantumCommon.IndexDegree
import QuantumCommon.IndexOrder
import QuantumCommon.IndexEntireFrameHalf
import QuantumReversibility.ExponentialZeroRationality

/-! A dimension bound from two observed rows, without an identification hypothesis. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory QuantumReversibility
open scoped ComplexOrder
set_option maxHeartbeats 1600000

variable {I J τ : Type} [Fintype I] [Fintype J] {r : ℝ}

theorem indexCurve_coprime {w a : I → ℝ} {v b : J → ℝ}
    (hw : ∀ i, 0 < w i) (ha : ∃ i j, a i ≠ a j)
    (hv : ∀ i, 0 < v i) (hb : ∃ i j, b i ≠ b j)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1,
      Real.log (indexCurve w a t) = r * Real.log (indexCurve v b t)) :
    ∃ p q : ℕ, Nat.Coprime p q ∧ r = (p:ℝ) / q ∧
      0 < p ∧ p < Fintype.card I ∧ 0 < q ∧ q < Fintype.card J := by
  obtain ⟨m,hm,hm',u,c,hu,hc,he⟩ := indexSum_merge w a hw ha
  obtain ⟨n,hn,hn',z,d,hz,hd,hf⟩ := indexSum_merge v b hv hb
  have : Nonempty I := ⟨ha.choose⟩
  have : Nonempty J := ⟨hb.choose⟩
  have hg : ∀ t : ℝ, Real.log (realPartSum u c t) = r * Real.log (realPartSum z d t) := by
    intro t
    have ht := indexCurve_extend hw hv h t
    unfold indexCurve at ht
    rw [he, hf] at ht
    simpa only [realPartSum, mul_comm t] using ht
  have hz' := expSum_diff_eq_of_real_log_ratio (by omega : 1 ≤ m) (by omega : 1 ≤ n) hu hz hg
  obtain ⟨p,q,hc',hr,hp,hp',_,hq,hq',_⟩ :=
    expSum_diff_eq_forces_rational_coprime_bounds hm' hm hn' hn hc hu hd hz hz'
  exact ⟨p,q,hc',hr,hp,by omega,hq,by omega⟩

variable [DecidableEq I] [DecidableEq J]
    {A B : Sq I} {C D : Sq J} {X : τ → Sq I} {Y : τ → Sq J}
    {F G : ℕ → ℕ → Prop}

theorem indexProfile_coprime (ha : State A) (hb : State B)
    (hc : State C) (hd : State D) (hne : A ≠ B)
    (h : ∀ s ∈ Set.Icc (0:ℝ) 1,
      Real.log (commonProfile A B s) = r * Real.log (commonProfile C D s)) :
    ∃ p q : ℕ, Nat.Coprime p q ∧ r = (p:ℝ) / q ∧
      0 < p ∧ p < Fintype.card I ∧ 0 < q ∧ q < Fintype.card J := by
  have hne' := profile_half_distinct ha hb hc hd hne (h _ (by constructor <;> norm_num))
  obtain ⟨w,a,hw,hab,hx⟩ := profile_index_frame ha.1 hb.1 ha.2 hb.2
  obtain ⟨v,b,hv,hcd,hy⟩ := profile_index_frame hc.1 hd.1 hc.2 hd.2
  apply indexCurve_coprime hw (hab hne) hv (hcd hne')
  intro s hs
  simpa only [indexCurve, hx s hs, hy s hs] using h s hs

/-- Only the two selected rows need to be faithful. Neither policy needs
to attain its supremum or contain every unassisted transformation. -/
theorem indexRate_coprime (i j : τ) (hx : ∀ k, IsQuantumState (X k))
    (hy : ∀ k, IsQuantumState (Y k)) (hxi : (X i).PosDef) (hxj : (X j).PosDef)
    (hyi : (Y i).PosDef) (hyj : (Y j).PosDef) (hne : X i ≠ X j) (hr : 0 < r)
    (hf : ∀ k l, F k l → witnessBlocks i X Y k l)
    (hg : ∀ k l, G k l → witnessBlocks i Y X k l)
    (hl : IsLUB (eventualRates F) r) (hk : IsLUB (eventualRates G) (1/r)) :
    ∃ p q : ℕ, Nat.Coprime p q ∧ r = (p:ℝ) / q ∧
      0 < p ∧ p < Fintype.card I ∧ 0 < q ∧ q < Fintype.card J :=
  indexProfile_coprime ⟨hxi,(hx i).2⟩ ⟨hxj,(hx j).2⟩ ⟨hyi,(hy i).2⟩ ⟨hyj,(hy j).2⟩ hne
    (fun _ hs => indexOrder_profile i j hx hy hr hf hg hl hk hs)

end QuantumCommon
