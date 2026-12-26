import AngleObservable
import AngleAnchor

noncomputable section
namespace AngleExtension
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles FlagMixture FlagPowers Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1750000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {X Y : Matrix I I ℂ} {S T U V G H : Matrix O O ℂ} {s C : ℝ}

structure Plan (X Y : Matrix I I ℂ) (S T : Matrix O O ℂ) (s C : ℝ) where
  σ : Finset Disk
  J : Type
  [finite : Fintype J]
  u : J → Trial X Y S T
  w : J → ℝ
  unit : 1 ∈ σ
  livesAt : ∀ i, lives σ (u i)
  nonneg : ∀ i, 0 ≤ w i
  pos : ∀ x ∈ σ, 0 < weight u w x
  left : ∀ x ∈ σ, arrival u w x s (fun i => (u i).A) ≤ (C*weight u w x) • (1 : Matrix O O ℂ)
  right : ∀ x ∈ σ, arrival u w x (s-1) (fun i => (u i).B) ≤ (C*weight u w x) • (1 : Matrix O O ℂ)

attribute [instance] Plan.finite

theorem plan_exists (hv : V.PosSemidef) (tv : V.trace = 1)
    (c : 1 < C) {M : ℝ} (a : Anchor X Y S T s C M) (emp : ¬ (sectionSet X Y S T s C).Nonempty) :
    Nonempty (Plan X Y S T s C) := by
  obtain ⟨σ,n,u,w,one,l,p,b⟩ := negative_sum a emp
  let A := fun i => (u i).A
  let B := fun i => (u i).B
  have hl (x : Disk) := arrival_pos u p x s (A := A) (fun i => (u i).left)
  have hr (x : Disk) := arrival_pos u p x (s-1) (A := B) (fun i => (u i).right)
  have q (x) (h : x ∈ σ) (G : Matrix O O ℂ) (g : G.PosSemidef) (t : G.trace.re = 1) :
      (G*arrival u w x s A).trace.re < C * weight u w x ∧
      (G*arrival u w x (s-1) B).trace.re < C * weight u w x := by
    have z : G.trace.re + (0 : Matrix O O ℂ).trace.re = 1 := by simp [t]
    have y := (add_comm _ _).trans z
    have j := b _ (probe_mem h g PosSemidef.zero z)
    have k := b _ (probe_mem h PosSemidef.zero g y)
    rw [probe_formula _ _ _ _ _ z] at j
    rw [probe_formula _ _ _ _ _ y] at k
    simpa only [Matrix.zero_mul,trace_zero,Complex.zero_re,add_zero,zero_add,sub_neg] using And.intro j k
  have pos (x) (h : x ∈ σ) : 0 < C * weight u w x :=
    lt_of_le_of_lt (Complex.nonneg_iff.mp (trace_product hv (hl x))).1
      (q x h V hv (by rw [tv,Complex.one_re])).1
  exact ⟨⟨σ,Fin n,u,w,one,l,p,
    fun x h => pos_of_mul_pos_right (pos x h) (zero_lt_one.trans c).le,
    fun x h => test_matrix (hl x) (pos x h) (fun G g t => (q x h G g t).1),
    fun x h => test_matrix (hr x) (pos x h) (fun G g t => (q x h G g t).2)⟩⟩

theorem comparison_plan (hx : X.PosSemidef) (hy : Y.PosSemidef) (e : Exclusive X Y)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tv : V.trace = 1)
    (a : Comparison X Y U V) {d : ℝ} (hd : 0 < d) (hd' : d < 1)
    (f : Factors (U+V) (blend d U V) S G) (g : Factors V V T H)
    (p : 0 ≤ s) (q : s ≤ 1) (c : 1 < C) :
    Nonempty (Plan X Y S T s C) := by
  obtain ⟨M,⟨k⟩⟩ := anchor_exists hx hy tx ty hu hv tv f g s c
  apply plan_exists hv tv c k
  rcases q.eq_or_lt with h|h
  · subst s
    exact endpoint hx hy tx ty hu hv tv f g c
  exact impossible_power hx hy e tx ty hu hv tv a hd hd' f g p h c k.controls

end AngleExtension
