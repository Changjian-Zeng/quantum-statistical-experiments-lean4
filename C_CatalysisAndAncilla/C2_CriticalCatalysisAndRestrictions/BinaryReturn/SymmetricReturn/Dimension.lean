import SymmetricReturn.PlainCut

noncomputable section
namespace SymmetricReturn
open Real LatticeReturn AuxiliaryRadius QuantumCommon FlagCriteria.Radius Filter Topology
open Matrix BlockDiagMemory
open scoped Kronecker

theorem unit_factor {I : Type} (X : Matrix I I ℂ) {Y : Matrix (Fin 1) (Fin 1) ℂ}
    (hy : Y.trace = 1) :
    (X ⊗ₖ Y).submatrix (Equiv.prodUnique I (Fin 1)).symm
      (Equiv.prodUnique I (Fin 1)).symm = X := by
  have h : Y default default = 1 := by simpa only [Matrix.trace,Fintype.sum_unique,diag_apply] using hy
  ext i j
  change X i j * Y default default = X i j
  rw [h,mul_one]

theorem unit_plain {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {X : Fin 2 → Matrix I I ℂ} {Y : Fin 2 → Matrix O O ℂ} {d n : ℕ} {K : Register 1}
    (h : available X Y d n K) : plainBlocks X Y n (n-d) := by
  obtain ⟨hk,Φ,hΦ⟩ := h
  refine ⟨relabel (Equiv.prodUnique _ (Fin 1)).symm (Equiv.prodUnique _ (Fin 1)).symm Φ,
    fun i => ?_⟩
  dsimp only at hΦ ⊢
  rw [← unit_factor (tensorPowerMat (X i) n) (hk.2.1 i).2,relabel_apply,hΦ i,unit_factor _ (hk.2.1 i).2]

variable {C D : Step} {J : ℝ}
theorem least_dimension (h : Contact C D J) (hj : 0 < J) (hs : J ≤ 1/10)
    (k : ℕ) (hk : 2 ≤ k)
    (level : log (sqrt (D.variance 0 / C.variance 0)) = J*((k:ℝ)-1/2)) :
    ∀ᶠ n : ℕ in atTop,
      IsLeast {m : ℕ | ∃ K : Register m, available C.diagonal D.diagonal (k-1) n K} 2 := by
  obtain ⟨r,_,_,s⟩ := paired_upper h hj hs k hk level
    (radius (C.variance 0) (D.variance 0) J/2+1) (by linarith)
  filter_upwards [s,ordinary_cut h hj k hk level] with n hn hcut
  refine ⟨⟨_,hn.1⟩,?_⟩
  rintro m ⟨K,hK⟩
  have hm : 0 < m := hK.1.1
  by_contra! he
  obtain rfl : m = 1 := by omega
  exact hcut.2 (unit_plain hK)

end SymmetricReturn
