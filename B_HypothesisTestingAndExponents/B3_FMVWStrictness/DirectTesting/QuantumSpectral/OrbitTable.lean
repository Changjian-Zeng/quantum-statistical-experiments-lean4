import QuantumSpectral.OrbitWeights
import QuantumSpectral.MomentSharp

noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

open ZeroInterDuality Set MeasureTheory Filter Topology
open scoped Matrix.Norms.Frobenius

variable {n k : ℕ}

def TableEval (n : ℕ) (U : Fin k → Matrix.unitaryGroup (Fin m) ℂ) (w : Fin k → ℝ)
    (C : ℝ) : Prop :=
  ∀ p : Space m → ℂ, Homogeneous n p → ∀ X : Space m,
    ‖p X‖^2 ≤ C * ∑ i, w i * ‖p (X * (U i).val)‖^2

theorem fixed_table (hm : 0 < m) (n : ℕ) :
    ∃ k : ℕ, k ≤ (Nat.multichoose (m^2) n)^2 ∧
      ∃ (U : Fin k → Matrix.unitaryGroup (Fin m) ℂ) (w : Fin k → ℝ),
        (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
        TableEval n U w (Nat.multichoose (m^2) n) ∧
        ∀ p : Space m → ℂ, Homogeneous n p → ∃ f, Trial m n f ∧
          ∀ X : Space m, f (X*Xᴴ) = ∑ i, w i * ‖p (X * (U i).val)‖^2 := by
  classical
  have hu := unitaryPowers_unitary m n
  obtain ⟨P,hP,hc,comm⟩ := orbit_mean (unitaryPowers_compact m n)
    (unitaryPowers_nonempty m n) (unitaryPowers_mul m n) hu
  have hr := (orbit_rank (unitaryPowers_subset m n) hc).trans (word_degree _ _)
  obtain ⟨F,sub,le,hF⟩ := moment_sharp (unitaryPowers_subset m n) hc
    ⟨((m^n : ℕ) : ℝ),by positivity,fun g hg => by rw [sq,hu g hg]; simp only [Matrix.trace_one, Fintype.card_fin,Complex.natCast_re]⟩
  obtain ⟨s,U,w,hpos,hw,eq⟩ := sample_expansion sub hF
  let e : Fin s.card ≃ ↥s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  have tot (a : ↥F → ℝ) : ∑ i, a (e i).val = ∑ i ∈ s, a i := by
    rw [Equiv.sum_comp e (fun j => a j.val),Finset.sum_coe_sort]
  let u := fun i => U (e i).val
  let t := fun i => w (e i).val
  have card : s.card ≤ Nat.multichoose (m^2) n ^ 2 := by
    have lb : s.card ≤ F.card := (Finset.card_le_univ _).trans_eq (Fintype.card_coe _)
    exact lb.trans (le.trans (Nat.pow_le_pow_left (word_degree _ _) 2))
  have both (p : Space m → ℂ) (hp : Homogeneous n p) :
      ∃ f, Trial m n f ∧ (∀ X : Space m, f (X*Xᴴ) = ∑ i, t i * ‖p (X * (u i).val)‖^2) ∧
        ∀ X : Space m, ‖p X‖^2 ≤ (Nat.multichoose (m^2) n : ℝ) * f (X*Xᴴ) := by
    obtain ⟨V,hV⟩ := (homogeneous_iff p).mp hp
    obtain ⟨W,h⟩ := orbit_flat_square hP V
    let f := fun A : Space m => expectation (matTensorPow A n) (W * Wᴴ)
    have hf : Trial m n f := ⟨_,posSemidef_self_mul_conjTranspose W,fun _ _ => rfl⟩
    let v := fun X : Space m => flat ((matTensorPow X n)ᴴ * V)
    have ve (X) : (star (v X) ⬝ᵥ P *ᵥ v X).re = f (X*Xᴴ) := by
      unfold v
      rw [h _ (unitary_commute comm X),Matrix.trace_mul_comm]
      simp only [f,expectation,word_mul,word_adj]
    refine ⟨f,hf,fun X => ?_,fun X => ?_⟩
    · rw [← ve,eq,← tot]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [u,t,v,flat_dot,conjTranspose_mul,conjTranspose_conjTranspose,
        Matrix.mul_assoc,hV,evalWord,word_mul]
    · have lo := orbit_estimate hP hc hu comm (v X)
      rw [ve] at lo
      have ev : star (v X) ⬝ᵥ flat (1 : Space (m^n)) = p X := by
        unfold v
        rw [flat_dot,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_one,hV,evalWord]
      rw [ev] at lo
      exact lo.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr)
        (hf.nonneg (posSemidef_self_mul_conjTranspose X)))
  refine ⟨_,card,u,t,fun i => hpos _ (e i).property,(tot w).trans hw,?_,?_⟩
  · intro p hp X
    obtain ⟨f,_,a,b⟩ := both p hp
    rw [← a X]
    exact b X
  · intro p hp
    obtain ⟨f,hf,a,_⟩ := both p hp
    exact ⟨f,hf,a⟩

end QuantumSpectral
