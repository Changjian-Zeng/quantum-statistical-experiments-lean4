import EffectIntegral
noncomputable section
namespace LieMemory
open Matrix Module MeasureTheory BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
variable {d h n m e : ℕ} {A D q δ c : ℝ}
  {ι ο : Type} [Fintype ι] [Fintype ο] [DecidableEq ι] [DecidableEq ο]
  {B : ℝ → Coordinates (2*e) → Space d} {x₀ : Coordinates (2*e)}
  {Φ : CPTPMap ι ο}

structure Rotation (Φ : CPTPMap ι ο) (n m e : ℕ)
    (B : ℝ → Coordinates (2*e) → Space d) (x₀ : Coordinates (2*e)) (δ A D q : ℝ) where
  test : Acceptance ο n m e B x₀ δ A D q
  R : Matrix ι ι ℂ
  state : IsQuantumState R
  U : Sample e → Matrix ο ο ℂ
  unit : ∀ z, (U z)ᴴ * U z = 1
  frame : (j : Fin Φ.krausLen) → Matrix ο (Fin (Φ.kraus j).rank) ℂ
  iso : ∀ j, (frame j)ᴴ * frame j = 1
  covers : ∀ j, frame j * (frame j)ᴴ * Φ.kraus j = Φ.kraus j

namespace Rotation
variable (S : Rotation Φ n m e B x₀ δ A D q)

def base (j : Fin Φ.krausLen) := Φ.kraus j * S.R * (Φ.kraus j)ᴴ

def weight (j : Fin Φ.krausLen) := (S.base j).trace.re

def part (z : Sample e) (j : Fin Φ.krausLen) := S.U z * S.base j * (S.U z)ᴴ

def law := S.test.ν.prod S.test.μ

def approve (z : Sample e) :=
  ∑ j, (S.part z j * S.test.selected z).trace.re

def loss (z : Sample e) :=
  ∑ j, ((1-S.frame j * (S.frame j)ᴴ)*S.part z j).trace.re

def compressed (z : Sample e) :=
  ∑ j, S.weight j * restrictedTrace (S.frame j) (S.test.selected z)

theorem base_positive (j : Fin Φ.krausLen) : (S.base j).PosSemidef :=
  S.state.1.mul_mul_conjTranspose_same _

theorem nonneg (j : Fin Φ.krausLen) : 0 ≤ S.weight j :=
  posSemidef_trace_re_nonneg (S.base_positive j)

theorem total : ∑ j, S.weight j = 1 := by
  have h : (∑ j, S.base j).trace = 1 := (Φ.apply_trace S.R).trans S.state.2
  rw [Matrix.trace_sum] at h
  simp only [weight,← Complex.re_sum,h,Complex.one_re]

theorem trace_part (z : Sample e) (j : Fin Φ.krausLen) :
    (S.part z j).trace.re = S.weight j := by
  rw [part,trace_mul_cycle,S.unit,Matrix.one_mul]
  rfl

theorem compare (z : Sample e) : S.approve z ≤ 2 * S.compressed z + 2 * S.loss z := by
  obtain ⟨hn,cap⟩ := S.test.selected_bounds z
  rw [approve,compressed,loss,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have hp : (S.part z j).PosSemidef := (S.base_positive j).mul_mul_conjTranspose_same _
  have b := branch_bound (S.iso j) hp hn cap
  rw [S.trace_part] at b
  exact b

theorem compressed_integrable : Integrable S.compressed S.law :=
  integrable_finsetSum _ fun j _ =>
    (S.test.trace_integrable (S.frame j)).const_mul (S.weight j)

theorem compressed_integral :
    (∫ z, S.compressed z ∂S.law) =
    ∑ j, S.weight j * restrictedTrace (S.frame j) S.test.effect := by
  unfold compressed law
  rw [integral_finsetSum _ (fun j _ =>
    (S.test.trace_integrable (S.frame j)).const_mul (S.weight j))]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul,S.test.trace_integral]

structure Accurate : Prop where
  approve_integrable : Integrable S.approve S.law
  loss_integrable : Integrable S.loss S.law
  high : 15/16 ≤ ∫ z, S.approve z ∂S.law
  low : (∫ z, S.loss z ∂S.law) ≤ 1/16

theorem projected_success (a : S.Accurate) :
    1/4 ≤ ∑ j, S.weight j * restrictedTrace (S.frame j) S.test.effect := by
  have b := integral_mono a.approve_integrable
    ((S.compressed_integrable.const_mul 2).add (a.loss_integrable.const_mul 2)) S.compare
  simp only [Pi.add_apply] at b
  rw [integral_add (S.compressed_integrable.const_mul 2) (a.loss_integrable.const_mul 2),
    integral_const_mul,integral_const_mul,S.compressed_integral] at b
  linarith [a.high,a.low]

def recorded (a : S.Accurate) : Recorded Φ n m e B x₀ δ A D q where
  test := S.test
  weight := S.weight
  nonneg := S.nonneg
  total := S.total
  frame := S.frame
  iso := S.iso
  covers := S.covers
  success := S.projected_success a

end Rotation

open scoped Matrix.Norms.Frobenius

theorem rotation_input {X : Fin h → Space d} {aux : Bool}
    (sep : SeparatedOn B x₀ δ c) (hc : 0 < c) (hD : 0 ≤ D) (hq : 0 < q)
    (plain : ∀ Φ : CPTPMap (Word d n) (Word d m), (∀ i, Φ.apply (copies X n i) = copies X m i) →
      ∃ S : Rotation Φ n m e B x₀ δ A D q, S.Accurate)
    (assisted : aux = true → ∀ k, ∀ C : Fin h → Space k, Admissible C →
      ∀ Φ : CPTPMap (Word d n × Fin k) (Word d m × Fin k),
      (∀ i, Φ.apply (copies X n i ⊗ₖ C i) = copies X m i ⊗ₖ C i) →
      ∃ S : Rotation Φ n m e B x₀ δ A D q, S.Accurate) :
    TestInput aux X n m e (D * (4*A/(c*q))^(2*e)) := by
  apply acceptance_input (A := A) sep hc hD hq
  · intro Φ hΦ
    obtain ⟨S,hS⟩ := plain Φ hΦ
    exact ⟨S.recorded hS⟩
  intro ha k C hc Φ hΦ
  obtain ⟨S,hS⟩ := assisted ha k C hc Φ hΦ
  exact ⟨S.recorded hS⟩

theorem orbit_test_bound {X : Fin h → Space d} (hf : ∀ i, IsFaithfulState (X i))
    (a : Fin h) (V : Set (directions X a)) (op : IsOpen V) (ne : V.Nonempty) :
    let e := exponent X a
    ∃ w ∈ V, ∃ Y : Fin (2*e) → directions X a, let σ := gibbs (anchor (X a) + w.val)
      IsFaithfulState σ ∧ LinearIndependent ℝ (fun j => action (Y j).val σ) ∧
      ∀ (x₀ : Coordinates (2*e)) (f : ℝ → Coordinates (2*e) → Space d),
      RegularAt f x₀ (tangent (fun j => action (Y j).val σ)) →
      ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ (A D q : ℝ), 0 ≤ D → 0 < q →
        ∀ (n m k : ℕ) (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
          (Φ : CPTPMap α β) (S : Rotation Φ n m e (movingPoint σ f) x₀ δ A D q),
        S.Accurate → (∀ j, (Φ.kraus j).rank ≤ k) →
        (m:ℝ)^e ≤ 4 * (D * (4*A/(c*q))^(2*e)) * (((n-m:ℕ):ℝ)+1)^(3*e) * k := by
  obtain ⟨w,hw,Y,hσ,li,geo⟩ := gibbs_geometry hf a V op ne
  refine ⟨w,hw,Y,hσ,li,?_⟩
  intro x₀ f reg
  obtain ⟨δ,c,hδ,hc,sep⟩ := geo x₀ f reg
  refine ⟨δ,c,hδ,hc,?_⟩
  intro A D q hD hq n m k α β _ _ _ _ Φ S ok hr
  exact ((S.recorded ok).toProjected sep hc hD hq).lower hr

end LieMemory
