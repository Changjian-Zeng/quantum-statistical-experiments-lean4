import QuantumCommon.BinRate
import QuantumCommon.BinPoint

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 2100000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K N : ℕ} {c : ℝ}

variable {H D : Type} [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]

theorem binDirect_half {A : Fin 2 → Sq H} {B : Fin 2 → Sq D} (h : BinDirect A B K c) :
    ∃ T : CPTPMap H D, T.apply (A 1) = B 1 ∧
      LoewnerLE (T.apply (A 0)) (((c/2:ℝ):ℂ) • B 0) := by
  obtain ⟨V,hv,R,he,hm,hs⟩ := h
  have hx : (A 0).PosDef ∧ R.PosDef := by
    obtain ⟨ha,hr,_⟩ := hs
    exact ⟨ha,hr⟩
  have hw := binPoint hx.1 hx.2 hv hs
  have hb := (binChannel_drop D _).apply_posSemidef hw
  rw [CPTPMap.apply_sub, CPTPMap.apply_smul, binChannel_drop_iso hv] at hb
  have ht := hm.add hb
  rw [sub_add_sub_cancel] at ht
  refine ⟨_,he,?_⟩
  have hd := ht.smul (show (0:ℂ) ≤ 2⁻¹ by exact inv_nonneg.mpr (by norm_num))
  rw [smul_sub, inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0), smul_smul] at hd
  rw [show (2:ℂ)⁻¹ * c = ((c/2:ℝ):ℂ) by push_cast; ring] at hd
  exact hd

/-- The whole-space screen needs no start or catalyst. -/
theorem binDirect_plain (hx : ∀ i, IsQuantumState (X i))
    (hu : binFailure X < 1) (hc : 2 ≤ c)
    (h : BinCriterion X Y n m K c) :
    plainBlocks X Y (n+binFlagCount (c/2) (binFailure X)) m := by
  obtain ⟨H,D,f,d,g,e,A,B,ha,hb,pre,_,_,post,hi⟩ := h
  obtain ⟨T,he,hdom⟩ := binDirect_half hi
  have h₀ : IsQuantumState (T.apply (A 0)) :=
    ⟨T.apply_posSemidef ha.1,(T.apply_trace _).trans ha.2⟩
  have weak : Exact A ![T.apply (A 0),B 1] := by
    refine ⟨T, fun i => ?_⟩
    fin_cases i
    · rfl
    · exact he
  have h₁ : 1 ≤ c/2 := by linarith
  obtain ⟨hE,hZ,hX,hq,hq'⟩ := binMiss_data (Z := X 1) (hx 0)
  have hin : ![X 0,X 1] = X := by funext i; fin_cases i <;> rfl
  have hout : ![B 0,B 1] = B := by funext i; fin_cases i <;> rfl
  have hw := exact_trans pre weak
  have hf := binFlag_exact n (binFlagCount (c/2) (binFailure X)) (hx 0) (hx 1)
    hE hZ hX hq hq' h₁ ((binFlag_count _ h₁ hq hu).mpr le_rfl) h₀ hb hdom
    (W := B 1) (by rw [hin]; exact hw)
  rw [hin, hout] at hf
  exact exact_trans hf post

end QuantumCommon
