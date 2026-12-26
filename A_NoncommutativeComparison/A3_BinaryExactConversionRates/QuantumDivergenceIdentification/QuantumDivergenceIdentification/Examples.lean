import QuantumDivergenceIdentification.States
import WordSource
import QuantumCommon.Pairs

noncomputable section
namespace QuantumDivergenceIdentification
open DivergenceBarycenter NestOrder Set
open scoped ENNReal

open Matrix QuantumCommon QCert BlockDiagMemory NestTensor
open scoped Kronecker MatrixOrder ComplexOrder

open WordFixed

def rowPair {I : Type} [Fintype I] [DecidableEq I] {A B : Sq I}
    (a : IsQuantumState A) (b : IsQuantumState B) : Rows where
  D := I
  val := ![A,B]
  state := by intro i; fin_cases i; exact a; exact b

theorem diag_incl {I : Type} [Fintype I] [DecidableEq I] (a b : I → ℝ) :
    LinearMap.range (diagLaw a).mulVecLin ≤ LinearMap.range (diagLaw b).mulVecLin ↔
    ∀ i, b i = 0 → a i = 0 := by
  constructor
  · intro h i hi
    obtain ⟨v,hv⟩ := h (show (diagLaw a).mulVecLin (fun _ => 1) ∈
      LinearMap.range (diagLaw a).mulVecLin from ⟨_,rfl⟩)
    simpa [diagLaw,mulVecLin_apply,mulVec_diagonal,hi] using (congrFun hv i).symm
  · rintro h _ ⟨x,rfl⟩
    refine ⟨fun i => a i * x i / b i,?_⟩
    ext i
    simp only [mulVecLin_apply,diagLaw,mulVec_diagonal]
    by_cases hi : b i = 0
    · simp [hi,h i hi]
    · exact mul_div_cancel₀ _ (by exact_mod_cast hi)

theorem diag_meet {I : Type} [Fintype I] [DecidableEq I] (a b : I → ℝ)
    (i : I) (ha : a i ≠ 0) (hb : b i ≠ 0) : HasMeet ![diagLaw a,diagLaw b] := by
  have e (c : I → ℝ) (h : c i ≠ 0) :
      Pi.single i (1:ℂ) ∈ LinearMap.range (diagLaw c).mulVecLin := by
    refine ⟨Pi.single i ((c i : ℂ)⁻¹),?_⟩
    rw [mulVecLin_apply,diagLaw,diagonal_mulVec_single,mul_inv_cancel₀ (by exact_mod_cast h : (c i:ℂ) ≠ 0)]
  exact ⟨_,by simp,arcOrbitProj_fix (e a ha),arcOrbitProj_fix (e b hb)⟩

def coherent : Sq (Fin 2) :=
  (1/2:ℝ) • vecMulVec (fun _ => (1:ℂ)) (star fun _ => (1:ℂ))

theorem coherent_state : IsQuantumState coherent := by
  refine ⟨(posSemidef_vecMulVec_self_star _).smul (by norm_num : (0:ℝ) ≤ 1/2),?_⟩
  norm_num [coherent,Matrix.trace,Fin.sum_univ_two,Complex.real_smul,vecMulVec_apply]

theorem coherent_profile :
    ¬HasMeet ![diagLaw ![1,0],coherent] ∧ diagLaw ![1,0] * coherent ≠ 0 := by
  constructor
  · rintro ⟨v,ne,ha,hb⟩
    have ha' : v ∈ LinearMap.range (diagLaw ![1,0]).mulVecLin :=
      ha ▸ arcOrbitProj_mem _ v
    have hb' : v ∈ LinearMap.range coherent.mulVecLin := hb ▸ arcOrbitProj_mem _ v
    obtain ⟨w,e⟩ := ha'
    obtain ⟨u,g⟩ := hb'
    have e1 : v 1 = 0 := by simpa [diagLaw,mulVec_diagonal] using (congrFun e 1).symm
    have g0 : v 0 = v 1 := by
      rw [← g]
      simp [coherent,vecMulVec_apply]
    apply ne
    ext i
    fin_cases i
    · exact g0.trans e1
    · exact e1
  · intro h
    have e := congrArg (fun A : Sq (Fin 2) => A 0 0) h
    norm_num [coherent,diagLaw,Matrix.diagonal_mul,Complex.real_smul,vecMulVec_apply] at e

end QuantumDivergenceIdentification
