import AngleLocal

noncomputable section
namespace AngleSmooth
open AngleLocal AngleCircle Real Set
open scoped ContDiff

abbrev Point := (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)

def domain : Set Point := {p |
  0 < p.1.1 ∧ 0 < p.1.2.1 ∧ 0 < p.1.2.2 ∧ p.1.1 * p.1.2.2 < p.1.2.1}

def interiorSet : Set Point := {p | p ∈ domain ∧
  0 < p.2.2.1 ∧ p.2.2.1 < p.2.1 ∧ 0 < p.2.2.2 ∧ p.2.2.2 < p.2.1}

theorem domain_open : IsOpen domain := by
  unfold domain
  simp only [Set.ofPred_and]
  repeat' apply IsOpen.inter
  all_goals apply isOpen_lt <;> fun_prop

theorem interior_open : IsOpen interiorSet := by
  unfold interiorSet
  simp only [Set.ofPred_and,Set.ofPred_mem_eq]
  repeat' apply IsOpen.inter
  all_goals first | exact domain_open | apply isOpen_lt <;> fun_prop

theorem ofReal_smooth (x : ℝ) : ContDiffAt ℝ ∞ Complex.ofReal x :=
  Complex.ofRealCLM.contDiff.contDiffAt

attribute [local fun_prop] ofReal_smooth

def exponent (p : Point) (t : ℝ) := phase p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2 t
def kernel (p : Point) (t : ℝ) := (Complex.exp (exponent p t)).re

theorem exponent_smooth {p : Point} {t : ℝ} (hp : p ∈ domain) (ht : |t| < π/2) :
    ContDiffAt ℝ ∞ exponent.uncurry (p,t) := by
  obtain ⟨hc,hs,hr,gap⟩ := hp
  obtain ⟨u,v⟩ := branch hc hs hr gap ht
  let f := fun q : Point × ℝ => leftArg q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.2
  let g := fun q : Point × ℝ => rightArg q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.2
  have df : ContDiffAt ℝ ∞ f (p,t) := by unfold f leftArg position; fun_prop
  have dg : ContDiffAt ℝ ∞ g (p,t) := by unfold g rightArg position; fun_prop
  have l : ContDiffAt ℝ ∞ (fun q => Complex.log (f q)) (p,t) :=
    ((Complex.contDiffAt_log u).restrict_scalars ℝ).comp (f := f) (p,t) df
  have r : ContDiffAt ℝ ∞ (fun q => Complex.log (g q)) (p,t) :=
    ((Complex.contDiffAt_log v).restrict_scalars ℝ).comp (f := g) (p,t) dg
  unfold f at l
  unfold g at r
  unfold Function.uncurry exponent phase
  fun_prop (disch := simp only; positivity)

theorem kernel_smooth {p : Point} {t : ℝ} (hp : p ∈ domain) (ht : |t| < π/2) :
    ContDiffAt ℝ ∞ kernel.uncurry (p,t) :=
  Complex.reCLM.contDiff.contDiffAt.comp _ (exponent_smooth hp ht).cexp

end AngleSmooth