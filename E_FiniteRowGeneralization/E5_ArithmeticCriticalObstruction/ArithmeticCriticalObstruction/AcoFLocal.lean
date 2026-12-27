import AcoBase
import TargetUpper

namespace ArithmeticCriticalObstruction
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

open Filter Topology CatalystCenterPetz

variable {ι I J : Type} [Fintype ι] [Nonempty ι] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {α : Type} {l : Filter α}

omit [Nonempty ι] in
theorem f_recover [DecidableEq ι] [Nonempty J]
    {A : ι → Sq I} {D Y : ι → Sq J} {U : Sq J} {a : ℝ} {Z : α → ι → Sq J}
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hu : U.PosDef)
    (hw : ∀ i, IsQuantumState (A i)) (hb : Exact A D) (hm : Exact A noisyLetter)
    (he : ∀ i, (1-a) • D i + a • U = Y i)
    (hs : ∀ᶠ x in l, ∀ i, IsQuantumState (Z x i))
    (hc : ∀ i, Tendsto (fun x => Z x i) l (𝓝 (Y i))) : ∀ᶠ x in l, Exact A (Z x) := by
  obtain ⟨F,hF⟩ := hb
  have hd (i : ι) : IsQuantumState (D i) := (hF i) ▸ F.apply_isQuantumState (hw i)
  let T (x : α) (i : ι) := a⁻¹ • (Z x i - (1-a) • D i)
  have hn := ha.1.ne'
  have hz : ∀ᶠ x in l, Exact noisyLetter (T x) := by
    apply letter_neighborhood hu
    · filter_upwards [hs] with x hx i
      refine ⟨by simp [T,IsHermitian,(hx i).1.isHermitian.eq,(hd i).1.isHermitian.eq],?_⟩
      dsimp only [T]
      rw [trace_smul,trace_sub,trace_smul,(hx i).2,(hd i).2,← one_smul ℝ (1:ℂ),
        smul_smul,mul_one,← sub_smul,sub_sub_cancel,inv_smul_smul₀ hn,one_smul]
    intro i
    have ht := ((hc i).sub (tendsto_const_nhds (x := (1-a) • D i))).const_smul a⁻¹
    rw [← he,add_sub_cancel_left,inv_smul_smul₀ hn] at ht
    exact ht
  filter_upwards [hz] with x h
  obtain ⟨G,hG⟩ := exact_trans hm h
  obtain ⟨H,hH⟩ := RowEmission.combine F G (sub_nonneg.mpr ha.2.le) ha.1.le (sub_add_cancel _ _)
  refine ⟨H,fun i => ?_⟩
  rw [hH,hF,hG]
  unfold T
  rw [smul_inv_smul₀ hn,add_sub_cancel]

omit [Fintype ι] [Nonempty ι] [Fintype I] [DecidableEq I] in
theorem f_word_near {X : ι → Sq I} {Z : α → ι → Sq I}
    (hc : ∀ i, Tendsto (fun x => Z x i) l (𝓝 (X i))) (k : ℕ) (i : ι) :
    Tendsto (fun x => tensorPowerMat (Z x i) k) l (𝓝 (tensorPowerMat (X i) k)) := by
  have h : Continuous (fun A : Sq I => tensorPowerMat A k) := by
    apply continuous_matrix
    intro a b
    simp only [tensorPowerMat_apply]
    fun_prop
  exact (h.tendsto _).comp (hc i)

end ArithmeticCriticalObstruction
