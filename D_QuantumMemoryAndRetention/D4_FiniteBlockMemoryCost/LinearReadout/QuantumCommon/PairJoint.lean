import QuantumCommon.PairFamily
import QuantumCommon.FrameTest
import QuantumCommon.RiskTotal

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

variable [Fintype F] {O : Type}

def instrumentLaw (x : Fin d → F → ℂ) (p : Fin d → ℝ)
    (K : Fin d → Fin d → Matrix (Fin 2) F ℂ) (w : Fin d → F → ℂ)
    (V : Fin d → Fin d → Matrix O (Fin 2) ℂ) :=
  riskJoin (fun i j => branchLaw x p (V i j * K i j)) (fun i => prefixEnergy x p (w i))

variable [DecidableEq F] {I : Type} [Fintype I]
    {x y a b v z : Fin d → F → ℂ} {p q : Fin d → ℝ}
    {τ : ℝ} {s : Fin d → Fin d → ℝ} {D : Matrix (Fin d) (Fin d) ℂ}
    [DecidableRel (weakPrefix x y τ)]
    (g : PairData x y a b v z p q τ s D)
    (M : I → Matrix F F ℂ) (hm : ∀ l, (M l).PosSemidef) (hs : ∑ l, M l = 1)

include g hm hs in
theorem pair_joint (w : Fin d → F → ℂ)
    (hw : ∀ i l, l < i → star (w i) ⬝ᵥ x l = 0)
    (hw' : ∀ i j, weakPrefix x y τ i j → star (w i) ⬝ᵥ y j = 0)
    (hk : instrumentComplete (weakBranch a b (weakPrefix x y τ) s D) w) :
    let K := weakBranch a b (weakPrefix x y τ) s D
    ∃ V : Fin d → Fin d → Matrix (I ⊕ Fin 2) (Fin 2) ℂ, (∀ i j, (V i j)ᴴ * V i j = 1) ∧
      ∀ u, 0 ≤ u → readoutRisk (instrumentLaw x p K w V) (instrumentLaw y q K w V) u ≤
        (2 : ℝ)^14 * (d : ℝ)^2 *
        readoutRisk (testRow M (spectralState x p)) (testRow M (spectralState y q)) u := by
  intro K
  obtain ⟨V,hV,hc⟩ := pair_family g M hm hs
  refine ⟨V,hV,?_⟩
  unfold instrumentLaw
  refine risk_total (weakPrefix x y τ)
    (A := fun i l => p i * readoutLaw M (v i) l) (B := fun j l => q j * readoutLaw M (z j) l)
    (test_row_nonneg hm x g.hp) (test_row_nonneg hm y g.hq)
    (fun i l => mul_nonneg (g.hp i) ((hm l).re_dotProduct_nonneg _))
    (fun j l => mul_nonneg (g.hq j) ((hm l).re_dotProduct_nonneg _))
    (frame_test hm v p g.fv) (frame_test hm z q g.fz) g.hr hc ?_ ?_
  · intro i j h
    have hz : K i j = 0 := ite_eq_right h
    simp [hz,branchLaw,funext_iff]
  · intro i u hu
    exact prefix_rest x y p q g.hx g.hy g.nx g.hp g.hq g.hd g.he M hm hs (w i)
      (prefix_vec_bound w (instrument_residual_le hk) i) i hu g.ht (hw i) (hw' i)

end QuantumCommon
