import QuantumCommon.Core

/-! Inclusion of matrix ranges and preservation of common nonorthogonal
vectors under tensor powers, including the zeroth power. -/

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
variable {ι : Type}

/-- A pure tensor in word coordinates. -/
def wordVec (v : ι → ℂ) (n : ℕ) (x : Fin n → ι) : ℂ := ∏ t, v (x t)

variable [Fintype ι]

theorem tensor_range_mono {A B : Matrix ι ι ℂ}
    (h : LinearMap.range A.mulVecLin ≤ LinearMap.range B.mulVecLin) (n : ℕ) :
    LinearMap.range (tensorPowerMat A n).mulVecLin ≤
      LinearMap.range (tensorPowerMat B n).mulVecLin := by
  classical
  have hc (j : ι) : ∃ u, B *ᵥ u = Aᵀ j := by
    apply h
    refine ⟨Pi.single j 1, ?_⟩
    change A *ᵥ Pi.single j 1 = Aᵀ j
    rw [Matrix.mulVec_single_one]
    rfl
  choose u hu using hc
  let D := Matrix.of fun i j => u j i
  have ha : A = B * D := by
    ext i j
    exact (congrFun (hu j) i).symm
  rw [ha, ← tensorPowerMat_mul]
  rintro _ ⟨x, rfl⟩
  refine ⟨tensorPowerMat D n *ᵥ x, ?_⟩
  exact Matrix.mulVec_mulVec x _ _

theorem wordVec_mem {A : Matrix ι ι ℂ} {v : ι → ℂ}
    (hv : v ∈ LinearMap.range A.mulVecLin) (n : ℕ) :
    wordVec v n ∈ LinearMap.range (tensorPowerMat A n).mulVecLin := by
  obtain ⟨u,rfl⟩ := hv
  refine ⟨wordVec u n, ?_⟩
  change tensorPowerMat A n *ᵥ wordVec u n = wordVec (A *ᵥ u) n
  funext x
  simp only [Matrix.mulVec, dotProduct, tensorPowerMat_apply, wordVec, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun t j => A (x t) j * u j)).symm

theorem wordVec_dot (v w : ι → ℂ) (n : ℕ) :
    star (wordVec v n) ⬝ᵥ wordVec w n = (star v ⬝ᵥ w)^n := by
  have h := Fintype.prod_sum (fun (_ : Fin n) (j : ι) => star (v j) * w j)
  simpa only [dotProduct, Pi.star_apply, wordVec, RCLike.star_def, map_prod,
    ← Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h.symm

end QuantumCommon
