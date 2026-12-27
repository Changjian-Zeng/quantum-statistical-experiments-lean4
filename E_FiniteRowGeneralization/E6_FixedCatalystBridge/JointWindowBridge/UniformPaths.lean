import CoupledPaths

noncomputable section
namespace LieMemory
open Matrix MeasureTheory BlockDiagMemory QuantumCommon
open scoped MatrixOrder ComplexOrder Topology Kronecker Matrix.Norms.Frobenius

variable {d n m e b h k : ℕ} {R : ℝ} {ρ : Space d} {ω : Space b}
  {Φ : CPTPMap (Word d n × Fin b) (Word d m × Fin b)} {X : Fin h → Space d}

structure OrbitWitness (Φ : CPTPMap (Word d n × Fin b) (Word d m × Fin b))
    (ρ : Space d) (ω : Space b) (e : ℕ) (R : ℝ) where
  B : ℝ → Coordinates (2*e) → Space d
  x₀ : Coordinates (2*e)
  δ : ℝ
  A : ℝ
  D : ℝ
  q : ℝ
  a : ℝ
  c : ℝ
  u : ℕ
  N : ReadoutData d u
  J : SampleRegion n m e B x₀ δ A D q
  F : Motion Φ e
  scale : ResolutionScale J N |a| c
  P : CoupledPath J F ρ ω a
  H : Sample e → Space d
  V : Sample e → Space b
  Y : Sample e → Matrix (Word d m × Fin b) (Word d m × Fin b) ℂ
  unit : ∀ᵐ z ∂J.ν.prod J.μ, (V z)ᴴ * V z = 1
  orbit : ∀ᵐ z ∂J.ν.prod J.μ, H z * ρ * (H z)ᴴ = B z.1 z.2
  fix : ∀ᵐ z ∂J.ν.prod J.μ, Y z * jointState m ρ ω * (Y z)ᴴ = jointState m ρ ω
  factor : ∀ᵐ z ∂J.ν.prod J.μ, F.U z = (tensorPowerMat (H z) m ⊗ₖ V z) * Y z
  bound : D * (4*A/(c*q))^(2*e) ≤ R

theorem OrbitWitness.rank (P : OrbitWitness Φ ρ ω e R)
    (hρ : IsFaithfulState ρ) (hω : IsFaithfulState ω)
    (fixed : auxMarginal (Φ.apply (jointState n ρ ω)) = ω)
    (le : m ≤ n) (hr : ∀ j, (Φ.kraus j).rank ≤ k) :
    (m:ℝ)^e ≤ 4 * R * (((n-m:ℕ):ℝ)+1)^(3*e) * k := by
  refine (coupled_rank P.P hρ hω fixed le P.scale P.unit P.orbit P.fix P.factor hr).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left P.bound (by norm_num))
      (by positivity)) (Nat.cast_nonneg _)

def WitnessSupply (X : Fin h → Space d) (ρ : Space d) (e : ℕ) (R : ℝ) (n m : ℕ) :=
  ∀ b, 0 < b → ∀ A : Fin h → Space b, (∀ i, (A i).PosDef) →
    ∀ ω : Space b, IsFaithfulState ω →
    ∀ Φ : CPTPMap (Word d n × Fin b) (Word d m × Fin b),
    auxMarginal (Φ.apply (jointState n ρ ω)) = ω →
    (∀ i, Φ.apply (copies X n i ⊗ₖ A i) ≤ copies X m i ⊗ₖ A i) →
    Nonempty (OrbitWitness Φ ρ ω e R)

theorem supplied_rank (hs : WitnessSupply X ρ e R n m) (hρ : IsFaithfulState ρ)
    (le : m ≤ n) (s : stationaryComparison k (copies X n) (copies X m) (tensorPowerMat ρ n)) :
    (m:ℝ)^e ≤ 4 * R * (((n-m:ℕ):ℝ)+1)^(3*e) * k := by
  obtain ⟨b,hb,A,hA,ω,hω,Φ,hr,hf,hc⟩ := s
  exact (hs b hb A hA ω hω Φ hf hc).some.rank hρ hω hf le hr

theorem shared_rank (hx : ∀ i, IsFaithfulState (X i)) (hρ : IsFaithfulState ρ)
    (le : m ≤ n) (hs : WitnessSupply X ρ e R n m)
    (s : sharedReturn k (copies X n) (copies X m)) :
    (m:ℝ)^e ≤ 4 * R * (((n-m:ℕ):ℝ)+1)^(3*e) * k := by
  have hp (t : ℕ) (i : Fin h) : (copies X t i).PosDef := tensorPowerMat_posDef (hx i).1 t
  exact supplied_rank hs hρ le (stationary_comparison (hp n) (hp m)
    (shared_comparison (hp n) (hp m) s) (tensorPowerMat_isFaithfulState hρ n))

theorem uniform_paths (aux : Bool) (hx : ∀ i, IsFaithfulState (X i)) (a : Fin h)
    (hrows : h ≠ 2 ∨ aux = false) (hρ : IsFaithfulState ρ) (hr : 0 < R)
    (tests : ∀ n m : ℕ, 0 < m → m ≤ n → WitnessSupply X ρ (exponent X a) R n m) :
    Uniform X aux (exponent X a) :=
  stationary_uniform aux hx a hrows hρ hr fun n m _ hm le =>
    supplied_rank (tests n m hm le) hρ le

end LieMemory
