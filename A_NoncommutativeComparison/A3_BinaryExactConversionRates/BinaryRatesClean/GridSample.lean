import GridRead
import OverlapWeight
import KrausChoice
import SourceColumns
import ScaleChoice
noncomputable section
namespace RegularBridge
open WindowBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 3000000

variable {D O F U : Type} [Fintype D] [DecidableEq D] [Fintype O] [DecidableEq O]
    [Fintype F] [DecidableEq F] [Fintype U] [DecidableEq U]
    {Γ : CPTPMap D O} {Ψ : CPTPMap F U} {X : Sq D} {Y : Sq O}
    {N : ℕ} {s g v : ℝ}

def Tests (Γ : CPTPMap D O) (X : Sq D) (Y : Sq O) (N : ℕ) (g s v : ℝ)
    (A B : Sq F) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
    (S : J → Sq J) (d : J → ℝ) (M : O → Sq O) (m : O → ℝ),
    ProjectionFamily S ∧ (∀ j, (S j).trace.re = 1) ∧ LabelFamily d g s N ∧
    ProjectionFamily M ∧ (∀ j, 0 < m j) ∧ (binEval M m).trace.re = v ∧
    ∀ z : F → ℂ, TraceTest Γ X Y S d M m s (star z ⬝ᵥ A *ᵥ z).re (star z ⬝ᵥ B *ᵥ z).re

omit [DecidableEq F] in
theorem sample_matrix {A B : Sq F} (hs : -1 < s) (hu : s < 1) (ne : s ≠ 0)
    (net : GridEstimate Γ X Y N g s) (hv : 0 < v)
    (ha : A.IsHermitian) (hb : B.IsHermitian) (test : Tests Γ X Y N g s v A B) :
    (0 < s → exp (-s*((g/4-g)*N+log v)) • B ≤ A) ∧
    (s < 0 → A ≤ exp (-s*((g/4-g)*N+log v)) • B) := by
  obtain ⟨J,fj,dj,S,d,M,m,sp,st,ld,mp,hm,tot,t⟩ := test
  obtain ⟨hd,dp,leak⟩ := label_power hs.le ne ld
  have e := fun z => read_test hs hu ne net sp st hd dp leak mp hm hv tot (t z)
  exact ⟨fun p => read_pos ha hb fun z => (e z).1 p,fun l => read_neg ha hb fun z => (e z).2 l⟩

def SignedNode (h s : ℝ) := s ∈ nodes h ∨ -s ∈ nodes h

theorem node_range {h w : ℝ} (hp : 0 < h) (hw : w ∈ nodes h) : 0 < w ∧ w < 1 := by
  obtain ⟨k,rfl,lt⟩ := hw
  exact ⟨by positivity,lt⟩

theorem sample_pair {A L W E : Type} [Fintype A] [Fintype L] [Fintype W] [Fintype E]
    {P : A → Sq F} {Q : L → Sq W} {T : Matrix W U ℂ}
    {K : E → Matrix U F ℂ} {x : A → ℝ} {y : L → ℝ} {h w : ℝ}
    {Z : ℝ → Sq D} {B : ℝ → Sq O}
    (hp : 0 < h) (hw : w ∈ nodes h) (hv : 0 < v)
    (p : ∀ i, 0 ≤ P i) (q : ∀ i, 0 ≤ effect T Q i)
    (dual : ∀ H, meanDualApply Ψ H = ∑ e, (K e)ᴴ*H*K e)
    (net : ∀ s, SignedNode h s → GridEstimate Γ (Z s) (B s) N g s)
    (tests : ∀ s, SignedNode h s → Tests Γ (Z s) (B s) N g s v (expo P (label x 0) s)
      (meanDualApply Ψ (expo (effect T Q) (label y 0) s))) :
    WindowBridge.Both P (fun j => ∑ e, (T*K e)ᴴ * Q j * (T*K e)) (label x 0)
      (label y ((g/4-g)*N+log v)) w := by
  obtain ⟨wp,wu⟩ := node_range hp hw
  have pos : SignedNode h w := Or.inl hw
  have neg : SignedNode h (-w) := Or.inr (by rwa [neg_neg])
  have a := (sample_matrix (by linarith) wu wp.ne' (net w pos) hv
    (expo_herm p _ _) (dual_herm Ψ (expo_herm q _ _)) (tests w pos)).1 wp
  have b := (sample_matrix (by linarith) (by linarith) (neg_ne_zero.mpr wp.ne') (net (-w) neg) hv
    (expo_herm p _ _) (dual_herm Ψ (expo_herm q _ _)) (tests (-w) neg)).2 (by linarith)
  rw [kraus_expo dual] at a b
  have shift (t : ℝ) : label y t = fun i => label y 0 i - t := by
    funext i
    simp [label]
  unfold WindowBridge.Both
  rw [shift ((g/4-g)*N+log v),expo_shift,expo_shift]
  exact ⟨a,b⟩

end RegularBridge
#print axioms RegularBridge.Tests
#print axioms RegularBridge.sample_matrix
#print axioms RegularBridge.SignedNode
#print axioms RegularBridge.node_range
#print axioms RegularBridge.sample_pair
