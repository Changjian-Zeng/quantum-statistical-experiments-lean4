import QuantumCommon.Balance
import QuantumCommon.SingularPairRealBlock
import QuantumCommon.MaskRatio
import QuantumCommon.MaskPartition
import QuantumCommon.Laws

/-! For a diagonal target, a tight interior order eliminates the
auxiliary system from an exact block conversion. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000
variable {I : Type} [Fintype I] [DecidableEq I] {p q : I → ℝ} {x y s : ℝ} {n m : ℕ}

theorem edge_power (hx : 0 ≤ x) (hy : 0 ≤ y) (s : ℝ) (n : ℕ) :
    edgeSeg (x^n) (y^n) s = edgeSeg x y s ^ n := by
  simpa using (edge_seg_prod (fun _ : Fin n => x) (fun _ => y) (fun _ => hx)
    (fun _ => hy) Finset.univ s).symm

omit [DecidableEq I] in
theorem edge_word_sum (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (s : ℝ) (m : ℕ) :
    ∑ w, edgeSeg (law p m w) (law q m w) s = (∑ i, edgeSeg (p i) (q i) s)^m := by
  have h := Fintype.prod_sum (fun (_ : Fin m) (i : I) => edgeSeg (p i) (q i) s)
  rw [← show (∏ _ : Fin m, ∑ i, edgeSeg (p i) (q i) s) =
    (∑ i, edgeSeg (p i) (q i) s)^m by simp,h]
  exact Finset.sum_congr rfl fun w _ =>
    (edge_seg_prod (fun j => p (w j)) (fun j => q (w j))
      (fun j => hp (w j)) (fun j => hq (w j)) Finset.univ s).symm

theorem tight_erase (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hP : IsQuantumState (diagonal (fun i => (p i:ℂ))))
    (hQ : IsQuantumState (diagonal (fun i => (q i:ℂ))))
    (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (he : (∑ i, edgeSeg (p i) (q i) s)^m = edgeSeg x y s ^ n) :
    let X := crossPair x y
    let Y := binaryRows (diagonal (fun i => (p i:ℂ))) (diagonal (fun i => (q i:ℂ)))
    let R := ∀ w, 0 < law p m w → 0 < law q m w → law p m w / law q m w = x^n / y^n
    (plainBlocks X Y n m ↔ R) ∧ (sharedBlocks X Y n m ↔ R) := by
  intro X Y R
  have hw : ∑ w, edgeSeg (law p m w) (law q m w) s = edgeSeg (x^n) (y^n) s := by
    rw [edge_word_sum hp hq,he,edge_power hx.1.le hy.1.le]
  have hx' : x^n ∈ Set.Ioc (0:ℝ) 1 := ⟨pow_pos hx.1 _,pow_le_one₀ hx.1.le hx.2⟩
  have hy' : y^n ∈ Set.Ioc (0:ℝ) 1 := ⟨pow_pos hy.1 _,pow_le_one₀ hy.1.le hy.2⟩
  have f (h : sharedBlocks X Y n m) : R := by
    obtain ⟨κ,ff,dd,K,L,hk,hl,hh,hf⟩ := h
    apply balanced_rigidity hk hl hh hx'.1 hy'.1 (law_nonneg _ m hp) (law_nonneg _ m hq) hs hw
    intro t
    rw [← law_diag, ← law_diag]
    exact real_block_lower hx hy hk hl hf s t
  have b (hr : R) : plainBlocks X Y n m := by
    have ha := tensorPowerMat_isQuantumState hP m
    have hb := tensorPowerMat_isQuantumState hQ m
    rw [law_diag] at ha hb
    have hc := ratio_prepare hx' hy' ha hb (law_nonneg _ m hp) (law_nonneg _ m hq) s hw hr
    rw [← law_diag,← law_diag] at hc
    have he' : (fun i => tensorPowerMat (Y i) m) = binaryRows
        (tensorPowerMat (diagonal (fun i => (p i:ℂ))) m)
        (tensorPowerMat (diagonal (fun i => (q i:ℂ))) m) := by
      funext i
      fin_cases i <;> rfl
    rw [plainBlocks,he']
    exact exact_trans (cross_codec ⟨hx.1.le,hx.2⟩ ⟨hy.1.le,hy.2⟩ n).1 hc
  exact ⟨⟨fun h => f (ordinary_shared h),b⟩,⟨f,fun h => ordinary_shared (b h)⟩⟩

end QuantumCommon
