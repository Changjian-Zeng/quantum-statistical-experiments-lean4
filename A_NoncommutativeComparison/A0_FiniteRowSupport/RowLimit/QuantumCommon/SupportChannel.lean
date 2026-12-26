import QuantumCommon.Amplify
import QuantumCommon.SignedBound
import QuantumCommon.SpanAdaptive
import QuantumCommon.Select

/-! Exact support synthesis from all intersection tests. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder
variable {ι ο τ : Type} [Fintype ι] [DecidableEq ι] [Fintype ο]
    {X : τ → Matrix ι ι ℂ} {Y : τ → Matrix ο ο ℂ}

theorem word_effect_of_span (h : (1 : Matrix ι ι ℂ) ∈ RowSpan X Y) :
    ∃ l : ℕ, 0 < l ∧ Realized (fun i => tensorPowerMat (X i) l) Y 1 := by
  obtain ⟨P,N,hp,hn,he⟩ := rowSpan_signed h
  obtain ⟨l,G,hl,hg,hf,hpos⟩ := signed_scale hp hn he
  exact ⟨l,hl,amplified_identity hl hg hf hpos⟩

theorem support_effect [Fintype τ] (hc : ∀ S T, Crosses X S T → Crosses Y S T) :
    ∃ n : ℕ, 0 < n ∧ Realized (fun i => tensorPowerMat (X i) n) Y 1 := by
  obtain ⟨b,hb,h⟩ := support_rowSpan X Y hc
  obtain ⟨l,hl,hu⟩ := word_effect_of_span h
  refine ⟨l*b, Nat.mul_pos hl hb, ?_⟩
  have h' := realized_reindex hu (flatWord ι l b)
  simp only [tensor_flatten _ l b, submatrix_one_equiv] at h' ⊢
  exact h'

variable [DecidableEq ο]

theorem support_channel [Fintype τ] (hc : ∀ S T, Crosses X S T → Crosses Y S T) :
    ∃ (n : ℕ) (_ : 0 < n) (Φ : CPTPMap (Fin n → ι) ο),
      ∀ i, LinearMap.range (Φ.apply (tensorPowerMat (X i) n)).mulVecLin ≤
        LinearMap.range (Y i).mulVecLin := by
  obtain ⟨n,hn,h⟩ := support_effect hc
  exact ⟨n,hn,h.channel⟩

theorem reserve_rows [Fintype τ] (hx : ∀ i, IsQuantumState (X i))
    (hc : ∀ S T, Crosses X S T → Crosses Y S T) :
    ∃ F : τ → Matrix ο ο ℂ, (∀ i, IsQuantumState (F i)) ∧
      (∀ i, LinearMap.range (F i).mulVecLin ≤ LinearMap.range (Y i).mulVecLin) ∧
      Prepared X F := by
  obtain ⟨n,hn,Φ,hΦ⟩ := support_channel hc
  exact ⟨fun i => Φ.apply (tensorPowerMat (X i) n),
    fun i => Φ.apply_isQuantumState (tensorPowerMat_isQuantumState (hx i) n),
    hΦ,n,hn,Φ,fun _ => rfl⟩

/-- Exact criterion for mapping into target supports. Matching the densities
requires a separate calibration step. -/
theorem support_channel_iff [Fintype τ] (hx : ∀ i, IsQuantumState (X i)) :
    (∃ (n : ℕ) (_ : 0 < n) (Φ : CPTPMap (Fin n → ι) ο),
      ∀ i, LinearMap.range (Φ.apply (tensorPowerMat (X i) n)).mulVecLin ≤
        LinearMap.range (Y i).mulVecLin) ↔
    ∀ S T, Crosses X S T → Crosses Y S T := by
  refine ⟨?_,support_channel⟩
  rintro ⟨n,_,Φ,h⟩ S T hst
  have ht := block_support_tests (X := X)
    (Y := fun i => Φ.apply (tensorPowerMat (X i) n)) (n := n)
    (fun i => (hx i).1) ⟨Φ,fun _ => rfl⟩
  obtain ⟨v,w,hv,hw,hvw⟩ := ht.2.2 S T hst
  exact ⟨v,w,fun i hi => h i (hv i hi),fun i hi => h i (hw i hi),hvw⟩

end QuantumCommon
