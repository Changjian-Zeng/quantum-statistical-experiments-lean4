import QuantumCommon.WaveFar

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

variable {I : Type} [Fintype I]

variable [Fintype F]

def waveSum (x : ℕ → I → F → ℂ) (N : ℕ) (i : I) : F → ℂ :=
  ∑ l ∈ Finset.range N, x l i

def waveCorr (u v : I → F → ℂ) : ℝ := ∑ i, waveReal (u i) (v i)

theorem wave_expand (x y : ℕ → I → F → ℂ) (N : ℕ) :
    waveCorr (waveSum x N) (waveSum y N) =
    ∑ l ∈ Finset.range N, ∑ j ∈ Finset.range N, waveCorr (x l) (y j) := by
  unfold waveCorr waveReal waveSum
  simp only [star_sum, sum_dotProduct]
  simp only [dotProduct_sum, Complex.re_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_comm

theorem wave_subtract (u v e : I → F → ℂ) :
    waveCorr (fun i => u i - e i) v = waveCorr u v - waveCorr e v := by
  simp only [waveCorr, waveReal, star_sub, sub_dotProduct, Complex.sub_re, Finset.sum_sub_distrib]

def waveControl (u v : I → F → ℂ) (D : ℝ) : Prop :=
  ∃ (g : I → ℝ) (A B L : ℝ), (∀ i, 0 ≤ g i) ∧ 0 ≤ L ∧ 0 ≤ A ∧ 0 ≤ B ∧
    (∑ i, g i * waveNorm (u i)^2 ≤ A^2) ∧ (∑ i, g i * waveNorm (v i)^2 ≤ B^2) ∧
    (∀ i, waveReal (u i) (v i) ≤ L * g i * (waveNorm (u i) * waveNorm (v i))) ∧
    L*A*B ≤ D

theorem wave_control {u v : I → F → ℂ} {D : ℝ} (h : waveControl u v D) :
    waveCorr u v ≤ D := by
  obtain ⟨g,A,B,L,hg,hl,hA,hB,ha,hb,hc,hd⟩ := h
  exact (wave_weighted u v g hg hl ha hb hA hB hc).trans hd

end QuantumCommon
