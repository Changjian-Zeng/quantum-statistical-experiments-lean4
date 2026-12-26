import QuantumCommon.PairData
import QuantumCommon.PairRead

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

variable [Fintype F] [DecidableEq F] {I : Type} [Fintype I]
    {x y a b v z : Fin d → F → ℂ} {p q : Fin d → ℝ}
    {τ : ℝ} {s : Fin d → Fin d → ℝ} {D : Matrix (Fin d) (Fin d) ℂ}
    [DecidableRel (weakPrefix x y τ)]
    (g : PairData x y a b v z p q τ s D)
    (M : I → Matrix F F ℂ) (hm : ∀ l, (M l).PosSemidef) (hs : ∑ l, M l = 1)

include g in
theorem pair_window (i j : Fin d) (hw : weakPrefix x y τ i j)
    (hM : ∀ l, (M l).PosSemidef) (hS : ∑ l, M l = 1) :
    ∃ V : Matrix (I ⊕ Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 ∧
      ∀ u, 0 ≤ u → readoutRisk (branchLaw x p (V * weakBranch a b (weakPrefix x y τ) s D i j))
        (branchLaw y q (V * weakBranch a b (weakPrefix x y τ) s D i j)) u ≤
      512*d * readoutRisk (fun l => p i * readoutLaw M (v i) l)
        (fun l => q j * readoutLaw M (z j) l) u +
        (49152*d*readoutRisk (testRow M (spectralState x p)) (testRow M (spectralState y q)) u)*s i j := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by have := i.isLt; omega)
  have ht : τ^2 ≤ 1 := by
    rw [g.ht]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨j',_,hk⟩ := prefix_first x y g.nx g.hy ht i
  obtain ⟨i',_,hl⟩ := prefix_first_left x y g.hx g.ny ht j
  have hδ : s i j ≤ 3/32 := by
    have hn (l : Fin d) (_ : l ∈ Finset.univ) :
        0 ≤ if weakPrefix x y τ i l then s i l else 0 := by
      split
      · exact le_trans (by positivity) (g.hn i l ‹_›)
      · exact le_rfl
    simpa only [ite_eq_left hw] using
      (Finset.single_le_sum hn (Finset.mem_univ j)).trans (g.hr i)
  have cross := fun (u : ℝ) (hu : 0 ≤ u) =>
    prefix_cross x y p q g.hx g.hy g.hp g.hq g.hd g.he M hM hS i j i' j' hu g.ht hw hk hl
  simp only [weakBranch, ite_eq_left hw]
  exact pair_read x y p q (a i) (b j) (v i) (z j) i j i' j'
    (g.nv i) (g.nz j) (g.hn i j hw) (g.hij i j hw) (g.hs i j hw) hδ g.hp g.hq
    (prefix_energy x p (a i) g.hx g.hp g.hd (g.na i) i
      fun l h => by rw [Matrix.star_dotProduct,g.ax l i h,star_zero])
    (prefix_energy x p (b j) g.hx g.hp g.hd (g.nb j) i'
      fun l h => by rw [Matrix.star_dotProduct,g.bx l j ((hl l).mpr h),star_zero])
    (prefix_energy y q (a i) g.hy g.hq g.he (g.na i) j'
      fun l h => g.ay i l ((hk l).mpr h))
    (prefix_energy y q (b j) g.hy g.hq g.he (g.nb j) j
      fun l h => by rw [Matrix.star_dotProduct,g.by' l j h,star_zero])
    M hM hS (fun u hu => (cross u hu).1) (fun u hu => (cross u hu).2.1)
      (fun u hu => (cross u hu).2.2)

end QuantumCommon
