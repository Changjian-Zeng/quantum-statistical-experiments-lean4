import QuantumSpectral.OrbitTable
import QuantumSpectral.MomentFull
import QuantumSpectral.MomentLower
import QuantumSpectral.MomentCost
import QuantumSpectral.MomentDegree

noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

open ZeroInterDuality Set MeasureTheory Filter Topology
open scoped Matrix.Norms.Frobenius

variable {n k : ℕ} {C : ℝ}

def ExactSampling (n : ℕ) (U : Fin k → Matrix.unitaryGroup (Fin m) ℂ) (w : Fin k → ℝ) : Prop :=
  ∀ p : Space m → ℂ, Homogeneous n p → ∃ f, Trial m n f ∧
    ∀ X : Space m, f (X*Xᴴ) = ∑ i, w i * ‖p (X * (U i).val)‖^2

theorem table_lower {U : Fin k → Matrix.unitaryGroup (Fin m) ℂ} {w : Fin k → ℝ}
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (hC : 0 ≤ C)
    (he : TableEval n U w C) (ex : ExactSampling n U w) :
    Nat.multichoose (m^2) n ≤ k ∧ (Nat.multichoose (m^2) n : ℝ) ≤ C := by
  classical
  let g := fun i => matTensorPow (U i).val n
  let G := unitaryPowers m n
  let d := m^n
  have dim : Module.finrank ℂ (Submodule.span ℂ G) = Nat.multichoose (m^2) n := by
    rw [unitaryPowers_span,word_degree_eq]
  have b (V : Space d) (Y) (hY : Y ∈ G) :
      ‖(Vᴴ * Y).trace‖^2 ≤ C * ∑ i, w i * ‖(Vᴴ * g i).trace‖^2 := by
    obtain ⟨Z,rfl⟩ := hY
    have h : Homogeneous n (evalWord n V) := (homogeneous_iff _).mpr ⟨V,fun _ => rfl⟩
    obtain ⟨f,_,a⟩ := ex _ h
    have t := he _ h Z.val
    have un : Z.val * Z.valᴴ = 1 := Z.property.2
    rw [← a Z.val,un,show (1 : Space m) = 1 * (1 : Space m)ᴴ by simp,a] at t
    simpa only [Matrix.one_mul,evalWord,g] using t
  rw [← dim]
  constructor
  · let F := Finset.univ.image g
    apply le_trans (sample_lower F _)
    · exact Finset.card_image_le.trans_eq (Finset.card_univ.trans (Fintype.card_fin k))
    · intro V h Y hY
      have t := b V Y hY
      simp only [show ∀ i, (Vᴴ * g i).trace = 0 from fun i =>
        h _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)), norm_zero,zero_pow (by decide : 2 ≠ 0),
        mul_zero,Finset.sum_const_zero] at t
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg ((Vᴴ*Y).trace)])
  · let R := fun Y : Space d => vecMulVec (flat Y) (star (flat Y))
    let P := ∑ i, w i • R (g i)
    have hc : P ∈ convexHull ℝ (R '' G) :=
      (convex_convexHull ℝ _).sum_mem (fun i _ => hw i) ht
        (fun i _ => subset_convexHull ℝ _ ⟨g i,⟨U i,rfl⟩,rfl⟩)
    have hp : P.PosSemidef := by
      have cv : Convex ℝ {A : Mat (Fin d × Fin d) | A.PosSemidef} :=
        fun _ hx _ hy _ _ ha hb _ => (PosSemidef.smul hx ha).add (PosSemidef.smul hy hb)
      exact convexHull_min (by rintro _ ⟨y, _, rfl⟩; exact posSemidef_vecMulVec_self_star (flat y))
        cv hc
    have t (v : Fin d × Fin d → ℂ) (Y) (hY : Y ∈ G) :
        ‖star v ⬝ᵥ flat Y‖^2 ≤ C * (star v ⬝ᵥ P *ᵥ v).re := by
      let V := unflat v
      have ev (Z : Space d) : star v ⬝ᵥ flat Z = (Vᴴ * Z).trace := flat_dot V Z
      rw [ev]
      apply (b V Y hY).trans
      apply mul_le_mul_of_nonneg_left _ hC
      have lin (A : Mat (Fin d × Fin d)) :
          star v ⬝ᵥ A *ᵥ v = (A * vecMulVec v (star v)).trace := by
        rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
      rw [lin]
      unfold P
      rw [Finset.sum_mul,Matrix.trace_sum,Complex.re_sum]
      apply le_of_eq
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.smul_mul,trace_smul,Complex.smul_re,smul_eq_mul,← lin,← ev]
      have key : R (g i) *ᵥ v = (star (flat (g i)) ⬝ᵥ v) • flat (g i) := by
        unfold R
        rw [vecMulVec_mulVec]
        ext j
        exact mul_comm _ _
      rw [key,dotProduct_smul,smul_eq_mul,star_dotProduct (flat (g i)),Complex.star_def,
        Complex.mul_re,Complex.conj_im,Complex.conj_re,neg_mul,sub_neg_eq_add,
        ← Complex.normSq_apply,Complex.normSq_eq_norm_sq]
    exact (Nat.cast_le.mpr (moment_full t)).trans (moment_cost hC hp hc t)

def evaluationCosts (m n : ℕ) : Set ℝ :=
  {c | 0 ≤ c ∧ ∃ (k : ℕ) (U : Fin k → Matrix.unitaryGroup (Fin m) ℂ) (w : Fin k → ℝ),
    (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ TableEval n U w c ∧ ExactSampling n U w}

theorem exact_evaluation (hm : 0 < m) (n : ℕ) :
    let D := Nat.multichoose (m^2) n
    IsLeast (evaluationCosts m n) (D:ℝ) ∧
    ∃ k : ℕ, D ≤ k ∧ k ≤ D^2 ∧
      ∃ (U : Fin k → Matrix.unitaryGroup (Fin m) ℂ) (w : Fin k → ℝ),
        (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ TableEval n U w D ∧ ExactSampling n U w := by
  obtain ⟨k,hk,U,w,hw,ht,e,z⟩ := fixed_table hm n
  have nn := fun i => (hw i).le
  exact ⟨⟨⟨Nat.cast_nonneg _,k,U,w,nn,ht,e,z⟩,by
    rintro c ⟨hc,_,_,_,hu,hv,he,hx⟩
    exact (table_lower hu hv hc he hx).2⟩,k,(table_lower nn ht (Nat.cast_nonneg _) e z).1,
      hk,U,w,hw,ht,e,z⟩

end QuantumSpectral
