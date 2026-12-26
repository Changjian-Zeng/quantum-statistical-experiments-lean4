import PinOrdLimitSpectral

noncomputable section
namespace PinOrd
open Matrix QuantumCommon QCert MeasureTheory Topology Filter Set
open scoped Matrix.Norms.Frobenius ComplexConjugate
set_option maxHeartbeats 1800000

open scoped MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I]
    {P Q A : Sq I} {d f : I → ℝ} {l u : ℝ}

def mask (U : Rot I) (d : I → ℝ) (F : ℝ → Prop) [DecidablePred F] :=
  spectral U (fun i => if F (d i) then 1 else 0)

theorem mask_proj (U : Rot I) (d : I → ℝ) (F : ℝ → Prop) [DecidablePred F] :
    Projector (mask U d F) := by
  refine ⟨spectral_hermitian _ _,?_⟩
  unfold mask
  rw [spectral_mul]
  congr 1
  funext i
  split <;> simp

theorem mask_commute (U : Rot I) (d : I → ℝ) (F : ℝ → Prop) [DecidablePred F]
    (c : Commute A (spectral U d)) : Commute A (mask U d F) :=
  spectral_commute (fun x => if F x then 1 else 0) c

theorem mask_lower (U : Rot I) (d : I → ℝ) (F : ℝ → Prop) [DecidablePred F]
    (p : ∀ x, F x → l ≤ x) : l • mask U d F ≤ spectral U d * mask U d F := by
  unfold mask
  rw [spectral_mul,spectral_scale]
  apply spectral_mono
  intro i
  split
  · simp only [mul_one]; exact p _ ‹_›
  · simp

theorem mask_upper (U : Rot I) (d : I → ℝ) (F : ℝ → Prop) [DecidablePred F]
    (p : ∀ x, F x → x ≤ u) : spectral U d * mask U d F ≤ u • mask U d F := by
  unfold mask
  rw [spectral_mul,spectral_scale]
  apply spectral_mono
  intro i
  split
  · simp only [mul_one]; exact p _ ‹_›
  · simp

structure Window (A E : Sq I) (l u : ℝ) : Prop extends Projector E where
  center : ∀ B : Sq I, Commute B A → Commute B E
  lower : l • E ≤ A * E
  upper : A * E ≤ u • E

theorem window_mask (U : Rot I) (d : I → ℝ) (l u : ℝ) :
    Window (spectral U d) (mask U d (fun x => l ≤ x ∧ x ≤ u)) l u :=
  ⟨mask_proj _ _ _,fun _ c => mask_commute _ _ _ c,
    mask_lower _ _ _ (fun _ p => p.1),mask_upper _ _ _ (fun _ p => p.2)⟩

theorem window_split (h : A.IsHermitian) (b : l ≤ u) :
    ∃ Q L H : Sq I, Window A Q l u ∧ Projector L ∧ Projector H ∧
      (∀ B : Sq I, Commute B A → Commute B L) ∧ A*L ≤ l • L ∧ u • H ≤ A*H ∧
      Q + L + H = 1 := by
  let U : Rot I := h.eigenvectorUnitary
  let d : I → ℝ := h.eigenvalues
  have e : A = spectral U d := h.spectral_theorem
  rw [e]
  refine ⟨_,mask U d (fun x => x < l),mask U d (fun x => u < x),window_mask U d l u,
    mask_proj _ _ _,mask_proj _ _ _,fun _ c => mask_commute _ _ _ c,
    mask_upper _ _ _ (fun _ p => p.le),mask_lower _ _ _ (fun _ p => p.le),?_⟩
  unfold mask
  rw [spectral_add,spectral_add,← spectral_one U]
  congr 1
  funext i
  by_cases a : d i < l
  · simp [a,not_le.mpr a,not_lt.mpr (a.le.trans b)]
  by_cases c : u < d i
  · simp [a,c,not_le.mpr c]
  · simp [a,c,not_lt.mp a,not_lt.mp c]

end PinOrd
#print axioms PinOrd.mask
#print axioms PinOrd.mask_proj
#print axioms PinOrd.mask_commute
#print axioms PinOrd.mask_lower
#print axioms PinOrd.mask_upper
#print axioms PinOrd.Window
#print axioms PinOrd.window_mask
#print axioms PinOrd.window_split
