import SpectralReturn.Channel
import SpectralReturn.Width

noncomputable section
namespace SpectralReturn
open Real Matrix LatticeReturn QuantumCommon FlagCriteria.Radius BlockDiagMemory
open AuxiliaryRadius Filter Topology
open scoped Kronecker MatrixOrder ComplexOrder
variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
variable {X : Fin 2 → Matrix I I ℂ} {Y : Fin 2 → Matrix O O ℂ} {C D : Step} {q J a : ℝ}

def displaced {r : ℕ} (K : Register r) (p t : ℝ) : Prop :=
  ∀ u v : Spec (Fin r), u.op = K 0 → v.op = K 1 →
    (∀ b : ℝ, p * mass u v ≤ outside u v b t) ∧
    (∀ b : ℝ, p*t^2*mass u v ≤ ∑ i, ∑ j, wt u v i j * (posn u v i j - b)^2) ∧
    ∃ i j k l, 0 < wt u v i j ∧ 0 < wt u v k l ∧ 2*t < posn u v i j - posn u v k l

def decay {r : ℕ} (K : Register r) (p t : ℝ) : Prop :=
  (CFC.sqrt (K 0) * CFC.sqrt (K 1)).trace.re ≤ 2/p * exp (-(t/2)) ∧
    rootFidelity (K 0) (K 1) ≤ √(2/p) * exp (-(t/4)) ∧
    (Commute (K 0) (K 1) → rootFidelity (K 0) (K 1) ≤ 2/p * exp (-(t/2)))

def barrier (X : Fin 2 → Matrix I I ℂ) (Y : Fin 2 → Matrix O O ℂ) (d : ℕ) (a : ℝ) : Prop :=
  ∃ p : ℝ, 0 < p ∧ ∀ᶠ n : ℕ in atTop, ∀ (r : ℕ) (K : Register r),
    available X Y d n K → displaced K p (a * √(n:ℝ)) ∧ decay K p (a * √(n:ℝ))

theorem displaced.decay_of {r : ℕ} {K : Register r} {p t : ℝ} (h : displaced K p t)
    (hk : PairwiseAux K) (hp : 0 < p) : decay K p t := by
  obtain ⟨u,hu⟩ := has_spec (hk.2.1 0)
  obtain ⟨v,hv⟩ := has_spec (hk.2.1 1)
  apply exp_estimates hk u v hu hv hp
  have g := (h u v hu hv).1 0
  rw [outside_zero] at g
  exact g.trans (tails u v (by rw [hu]; exact hk.2.1 0) (by rw [hv]; exact hk.2.1 1) _)

theorem obstruction (x : Model X C q J) (y : Model Y D q J)
    (hq : 0 < q) (d : ℕ) (ha : 0 < a) (hu : C.variance 0 < D.variance 0)
    (h : (d:ℝ)*J < exponent (q^2 * C.variance 0) (q^2 * D.variance 0) a) :
    barrier X Y d a := by
  obtain ⟨c,M,hc,hm,ev⟩ := window hq d ha hu h
  let p := c/(c+M)
  have hp : 0 < p := div_pos hc (add_pos hc hm)
  refine ⟨p,hp,?_⟩
  filter_upwards [ev,eventually_ge_atTop d] with n hg hn
  intro r K hk
  suffices a₁ : displaced K p (a*√(n:ℝ)) from ⟨a₁,a₁.decay_of hk.1 hp⟩
  intro u v h₀ h₁
  have g (s : ℝ) : p * mass u v ≤ outside u v s (a*√(n:ℝ)) :=
    displacement hc hm u v _ hg (channel x y hn hk.2 u v h₀ h₁ s)
  have pos := mass_pos u v (by rw [h₀]; exact hk.1.2.1 0)
    (by rw [h₁]; exact hk.1.2.1 1) (by rw [h₀,h₁]; exact hk.1.2.2 0 1)
  exact ⟨g,geometry u v hp (by positivity) pos g⟩

def threshold (u v J : ℝ) (d : ℕ) :=
  √((log (v/u) - 2*(d:ℝ)*J)/(1/u-1/v))

theorem threshold_pos {u v : ℝ} (hu : 0 < u) (hv : u < v) {d : ℕ}
    (h : (d:ℝ)*J < log (√(v/u))) : 0 < threshold u v J d := by
  rw [log_sqrt (div_nonneg (hu.trans hv).le hu.le)] at h
  exact sqrt_pos.mpr (div_pos (by linarith) (sub_pos.mpr (one_div_lt_one_div_of_lt hu hv)))

theorem threshold_test {u v : ℝ} (hu : 0 < u) (hv : u < v) {d : ℕ}
    (ha : 0 < a) (h : a < threshold u v J d) : (d:ℝ)*J < exponent u v a := by
  have t := (lt_sqrt ha.le).mp h
  rw [lt_div_iff₀ (sub_pos.mpr (one_div_lt_one_div_of_lt hu hv)),
    log_div (hu.trans hv).ne' hu.ne'] at t
  unfold exponent
  linarith

end SpectralReturn
