import PureBoundaryPower.Basic
import PureBoundaryPower.PureBoundaryMeasureRigidity
import PureBoundaryPower.QubitBoundaryPowerOrder
import PureBoundaryPower.DimensionFreeProductStability

/-!
# Master Theorem Inventory for Pure-State Boundary Rigidity, Qubit Power-Order Range, and Dimension-Free Product Stability

This module consolidates and re-exports under `PureBoundaryPower.Master` all flagship machine-checked
theorems across the three pillars of the repository:

1. **Pillar I (`PureBoundaryMeasureRigidity`)**:
   - Exponential certainty-equivalent boundary kernel `K_t(v, Q)` on unit vectors and positive-definite
     complex matrices: limit at `t = 0`, global continuity, monotonicity on `ℝ`, and pure-state
     sandwich bounds `(v† Q⁻¹ v)⁻¹ ≤ exp(K_t(v, Q)) ≤ v† Q v` on `[-1, 1]`.
   - Quantum decoherence mixture inequality rigidity on general Borel probability measures on `[-1, 1]`:
     separated positive intervals violation, positive-side at-most-single-atom rigidity (`u δ_r`),
     atomlessness at `0` with finite negative inverse moment and `q u / r ≥ s + q ∫ |t|⁻¹ dμ_-`,
     and full two-class measure classification.
   - True Kubo-Ando weighted operator geometric mean `P #_θ T` rank-one pure-state limit
     `((v v† + ε I) #_θ T) → (v† T⁻¹ v)^(-θ) v v†`, together with exact operator-geometric-mean
     and sandwiched-trace realizations for all Class I and Class II finite atomic measures.

2. **Pillar II (`QubitBoundaryPowerOrder`)**:
   - Full-dimensional Loewner-Heinz operator monotonicity (`0 ≤ α ≤ 1, 0 ≺ A ≤ B ⟹ A^α ≤ B^α,
     B^(-α) ≤ A^(-α), B⁻¹ ≤ A⁻¹, log A ≤ log B`) on `Matrix (Fin d) (Fin d) ℂ`.
   - Full-dimensional sufficiency of `x a ≤ 1, y b ≤ 1` for boundary kernel power monotonicity and
     two-slot monotonicity of the sandwiched power functional `Tr(D^(q y / (2 z)) C^(s x / z) D^(q y / (2 z)))^z`.
   - Out-of-range necessity: dyadic second-derivative negative determinant theorem at rational
     weights `p = 1 / (1 + k^2)`, explicit mixed negative measure verification `det B_p = -91809 / 13456 < 0`,
     and two explicit limit-free rational `2 × 2` positive-definite rank-one counterexamples on
     `Matrix (Fin 2) (Fin 2) ℂ` (root fidelity drop `-136392 / 349525 < 0` and operator geometric
     mean trace drop `-12705629790533766264 / 553686436222464843925 < 0`).

3. **Pillar III (`DimensionFreeProductStability`)**:
   - Dimension-free `1`-Lipschitz stability `|log Tr(exp X) - log Tr(exp Y)| ≤ ‖X - Y‖` (constant `1`),
     dimension-free Strang-splitting, sandwiched, and operator-geometric-mean logarithmic error bounds,
     and the dimension-free asymmetric product/square stability sandwich
     `-C_{R, s} a b ≤ log ϕ(P, Q) - log Tr(exp(s log P + q log Q)) ≤ C'_{R, s} min(a^2, b^2)`.
   - Noncommuting Pauli qubit (`P(ε) = exp(ε Z), Q(ε) = exp(ε X)`) explicit hyperbolic closed forms
     for `L(ε)`, `F(ε)`, `P(ε)^a #_θ Q(ε)^b`, and `G(ε)`, together with the simultaneous sharp
     fourth-order limits `(log G(ε) - log L(ε)) / ε^4 → -(1 / 3) s (1 - s) a b` and
     `(log F(ε) - log L(ε)) / ε^4 → (1 / 6) u^2 s^2 q^2 = (1 / 6) min(q^2 a^2, s^2 b^2)`.
-/

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator NNReal Topology
open Matrix Filter Set MeasureTheory

namespace PureBoundaryPower.Master

/-! ## Pillar I: Pure-State Boundary Measure Rigidity and Operator Geometric Mean Realizations -/

/-- Continuity of the pure-state boundary kernel `K_t(v, Q)` at `t = 0`. -/
theorem tendsto_boundaryKernel_zero {d : ℕ} {v : Fin d → ℂ} (hv : IsUnitVec v)
    {Q : Matrix (Fin d) (Fin d) ℂ} (hQ : Q.PosDef) :
    Tendsto (fun t => boundaryKernel t v Q) (𝓝[≠] 0) (𝓝 (boundaryKernel 0 v Q)) :=
  PureBoundaryPower.tendsto_boundaryKernel_zero hv hQ

/-- Global continuity of `t ↦ K_t(v, Q)` on `ℝ`. -/
theorem continuous_boundaryKernel {d : ℕ} {v : Fin d → ℂ} (hv : IsUnitVec v)
    {Q : Matrix (Fin d) (Fin d) ℂ} (hQ : Q.PosDef) :
    Continuous (fun t => boundaryKernel t v Q) :=
  PureBoundaryPower.continuous_boundaryKernel hv hQ

/-- Global monotonicity of `t ↦ K_t(v, Q)` on `ℝ`. -/
theorem monotone_boundaryKernel {d : ℕ} {v : Fin d → ℂ} (hv : IsUnitVec v)
    {Q : Matrix (Fin d) (Fin d) ℂ} (hQ : Q.PosDef) :
    Monotone (fun t => boundaryKernel t v Q) :=
  PureBoundaryPower.monotone_boundaryKernel hv hQ

/-- Pure-state boundary sandwich bounds `(v† Q⁻¹ v)⁻¹ ≤ exp(K_t(v, Q)) ≤ v† Q v` for all `t ∈ [-1, 1]`. -/
theorem pure_boundary_sandwich_bounds {d : ℕ} {v : Fin d → ℂ} (hv : IsUnitVec v)
    {Q : Matrix (Fin d) (Fin d) ℂ} (hQ : Q.PosDef) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    (quadForm v Q⁻¹)⁻¹ ≤ Real.exp (boundaryKernel t v Q) ∧
      Real.exp (boundaryKernel t v Q) ≤ quadForm v Q :=
  PureBoundaryPower.pure_boundary_sandwich_bounds hv hQ ht

/-- Strict violation of the quantum decoherence mixture inequality whenever `μ` assigns positive
mass to two separated positive intervals `[r₁, r₂]` and `[r₃, 1]` (`0 < r₁ ≤ r₂ < r₃ ≤ 1`). -/
theorem separated_positive_intervals_violation {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {r₁ r₂ r₃ : ℝ} (hr₁ : 0 < r₁) (hr12 : r₁ ≤ r₂) (hr23 : r₂ < r₃) (hr₃ : r₃ ≤ 1)
    (hm1 : 0 < μ (Set.Icc r₁ r₂)) (hm2 : 0 < μ (Set.Icc r₃ 1)) :
    let c := r₁ / 2
    let r₀ := (r₂ + r₃) / 2
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (n : ℕ) (hn1 : 1 ≤ n), N₀ ≤ n →
      let Xn := twoPtPosDist 1 c (half_pos hr₁) n hn1
      let Yn := twoPtPosDist 2 (c + r₀) (add_pos (half_pos hr₁)
        (half_pos (add_pos (lt_of_lt_of_le hr₁ hr12)
          (lt_trans (lt_of_lt_of_le hr₁ hr12) hr23)))) n hn1
      (2 : ℝ) ^ (-s) *
          (boundaryMeasureFunctional μ (1 - s) Xn + boundaryMeasureFunctional μ (1 - s) Yn) <
        boundaryMeasureFunctional μ (1 - s) (Xn.mix (1 / 2) (by norm_num) (by norm_num) Yn) :=
  PureBoundaryPower.separated_positive_intervals_violation hsupp hs0 hs1 hr₁ hr12 hr23 hr₃ hm1 hm2

/-- Positive-side single-atom rigidity: any probability measure on `[-1, 1]` satisfying the quantum
decoherence mixture bound has at most a single point atom on `(0, 1]`. -/
theorem positive_side_single_atom_rigidity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hdec : SatisfiesDecoherenceBound μ s) :
    μ (Set.Ioc (0 : ℝ) 1) = 0 ∨
      ∃! r : ℝ, r ∈ Set.Ioc (0 : ℝ) 1 ∧
        0 < μ {r} ∧
        μ (Set.Ioc (0 : ℝ) 1 \ {r}) = 0 ∧
        μ.restrict (Set.Ioc (0 : ℝ) 1) = (μ {r}) • Measure.dirac r :=
  PureBoundaryPower.positive_side_single_atom_rigidity hsupp hs0 hs1 hdec

/-- Atomlessness at `0` and exact negative inverse-moment inequality when a positive atom `u δ_r`
(`u > 0`, `0 < r ≤ 1`) is present. -/
theorem positive_atom_zero_atomless_and_inverse_moment_bound
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hdec : SatisfiesDecoherenceBound μ s)
    {r u : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hu : u ∈ Set.Ioc (0 : ℝ) 1)
    (hpos : μ.restrict (Set.Ioc (0 : ℝ) 1) = ENNReal.ofReal u • Measure.dirac r) :
    μ {0} = 0 ∧
      IntegrableOn (fun t : ℝ => |t|⁻¹) (Set.Ico (-1 : ℝ) 0) μ ∧
      s + (1 - s) * (∫ t in Set.Ico (-1 : ℝ) 0, |t|⁻¹ ∂μ) ≤ (1 - s) * u / r :=
  PureBoundaryPower.positive_atom_zero_atomless_and_inverse_moment_bound
    hsupp hs0 hs1 hdec hr hu hpos

/-- Complete two-class structural classification of pure-state boundary probability measures on
`[-1, 1]` satisfying the quantum decoherence mixture inequality. -/
theorem pure_boundary_measure_two_class_classification
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hdec : SatisfiesDecoherenceBound μ s) :
    μ (Set.Ioc (0 : ℝ) 1) = 0 ∨
      ∃ r ∈ Set.Ioc (0 : ℝ) 1, ∃ u ∈ Set.Ioc (0 : ℝ) 1,
        μ.restrict (Set.Ioc (0 : ℝ) 1) = ENNReal.ofReal u • Measure.dirac r ∧
        μ {0} = 0 ∧
        IntegrableOn (fun t : ℝ => |t|⁻¹) (Set.Ico (-1 : ℝ) 0) μ ∧
        s + (1 - s) * (∫ t in Set.Ico (-1 : ℝ) 0, |t|⁻¹ ∂μ) ≤ (1 - s) * u / r :=
  PureBoundaryPower.pure_boundary_measure_two_class_classification hsupp hs0 hs1 hdec

/-- Rank-one pure-state limit for the weighted operator geometric mean of a positive-definite family
`A(ε) → c v v†`. -/
theorem tendsto_opGeomMean_rankOne {d : ℕ} {v : Fin d → ℂ} (hv : IsUnitVec v)
    {T : Matrix (Fin d) (Fin d) ℂ} (hT : T.PosDef)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    {c : ℝ} (hc : 0 < c)
    {A : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hA_pos : ∀ᶠ (ε : ℝ) in 𝓝[>] (0 : ℝ), (A ε).PosDef)
    (hA_lim : Tendsto A (𝓝[>] (0 : ℝ)) (𝓝 ((c : ℂ) • pureProj v))) :
    Tendsto (fun ε => opGeomMean (A ε) T θ) (𝓝[>] (0 : ℝ))
      (𝓝 (((c ^ (1 - θ) * (quadForm v T⁻¹) ^ (-θ) : ℝ) : ℂ) • pureProj v)) :=
  PureBoundaryPower.tendsto_opGeomMean_rankOne hv hT hθ0 hθ1 hc hA_pos hA_lim

/-- Regularized pure-projection limit `(v v† + ε I) #_θ T → (v† T⁻¹ v)^(-θ) v v†` as `ε ↓ 0`. -/
theorem tendsto_opGeomMean_pureProj_reg {d : ℕ} {v : Fin d → ℂ} (hv : IsUnitVec v)
    {T : Matrix (Fin d) (Fin d) ℂ} (hT : T.PosDef)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun ε : ℝ => opGeomMean (pureProj v + (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) T θ)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((((quadForm v T⁻¹) ^ (-θ) : ℝ) : ℂ) • pureProj v)) :=
  PureBoundaryPower.tendsto_opGeomMean_pureProj_reg hv hT hθ

/-- Exact iterated operator-geometric-mean realization for all Class I finite negative atomic
measures. -/
theorem classOne_finite_atomic_realization {d k : ℕ}
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {a m : Fin k → ℝ} (ha : ∀ j, 0 < a j) (hm : ∀ j, 0 ≤ m j)
    {v : Fin d → ℂ} (hv : IsUnitVec v)
    {Q : Matrix (Fin d) (Fin d) ℂ} (hQ : Q.PosDef) :
    ∃ ϕ_lim : ℝ, 0 < ϕ_lim ∧
      Tendsto (fun ε : ℝ =>
        classOneFunctional s a m (pureProj v + (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) Q)
        (𝓝[>] (0 : ℝ)) (𝓝 ϕ_lim) ∧
      Real.log ϕ_lim = (1 - s) * ∑ j : Fin k, m j * boundaryKernel (-(a j)) v Q :=
  PureBoundaryPower.classOne_finite_atomic_realization hs0 hs1 ha hm hv hQ

/-- Exact composite operator-geometric-mean and sandwiched-trace realization for all Class II
finite atomic measures satisfying the inverse-moment condition. -/
theorem classTwo_finite_atomic_realization {d k : ℕ}
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {a m : Fin k → ℝ} (ha : ∀ j, 0 < a j) (hm : ∀ j, 0 ≤ m j)
    {u r : ℝ} (hu : 0 < u) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (h_inv_mom : s + (1 - s) * (∑ j : Fin k, m j / a j) ≤ (1 - s) * u / r)
    {v : Fin d → ℂ} (hv : IsUnitVec v)
    {Q : Matrix (Fin d) (Fin d) ℂ} (hQ : Q.PosDef) :
    let q := 1 - s
    let b := s + q * ∑ j : Fin k, m j / a j
    let h := 1 / (b + q * u)
    let lam := h * b
    let z := h * q * u / r
    max lam (1 - lam) ≤ z ∧
      ∃ ϕ_lim : ℝ, 0 < ϕ_lim ∧
        Tendsto (fun ε : ℝ =>
          classTwoFunctional s a m u r
            (pureProj v + (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) Q)
          (𝓝[>] (0 : ℝ)) (𝓝 ϕ_lim) ∧
        Real.log ϕ_lim =
          q * ((∑ j : Fin k, m j * boundaryKernel (-(a j)) v Q) + u * boundaryKernel r v Q) :=
  PureBoundaryPower.classTwo_finite_atomic_realization hs0 hs1 ha hm hu hr0 hr1 h_inv_mom hv hQ

/-! ## Pillar II: Qubit Boundary Determines Full-Dimensional Power-Order Range and Rational Counterexamples -/

/-- Full-dimensional Loewner-Heinz theorem (`0 ≤ α ≤ 1, 0 ≤ A ≤ B ⟹ A^α ≤ B^α`). -/
theorem loewner_heinz_rpow {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hA : A.PosSemidef) (hAB : A ≤ B) :
    matRpow A α ≤ matRpow B α :=
  PureBoundaryPower.loewner_heinz_rpow hα0 hα1 hA hAB

/-- Full-dimensional negative-power Loewner-Heinz theorem (`0 ≤ α ≤ 1, 0 ≺ A ≤ B ⟹ B^(-α) ≤ A^(-α)`). -/
theorem loewner_heinz_neg_rpow {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B) :
    matRpow B (-α) ≤ matRpow A (-α) :=
  PureBoundaryPower.loewner_heinz_neg_rpow hα0 hα1 hA hB hAB

/-- Full-dimensional operator logarithm monotonicity (`0 ≺ A ≤ B ⟹ log A ≤ log B`). -/
theorem loewner_heinz_log {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B) :
    matLog A ≤ matLog B :=
  PureBoundaryPower.loewner_heinz_log hA hB hAB

/-- Full-dimensional matrix inverse antitonicity (`0 ≺ A ≤ B ⟹ B⁻¹ ≤ A⁻¹`). -/
theorem loewner_heinz_inv {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B) :
    B⁻¹ ≤ A⁻¹ :=
  PureBoundaryPower.loewner_heinz_inv hA hB hAB

/-- Pointwise pure-state boundary kernel power monotonicity when `x a ≤ 1` and `|t| ≤ a`. -/
theorem boundaryKernel_power_mono {d : ℕ} {v : Fin d → ℂ} (hv : IsUnitVec v)
    {C C' : Matrix (Fin d) (Fin d) ℂ} (hC : C.PosDef) (hC' : C'.PosDef) (hCC' : C ≤ C')
    {x a t : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (hxa : x * a ≤ 1) (ht : |t| ≤ a) :
    boundaryKernel t v (matRpow C x) ≤ boundaryKernel t v (matRpow C' x) :=
  PureBoundaryPower.boundaryKernel_power_mono hv hC hC' hCC' hx ha hxa ht

/-- Integral pure-state boundary kernel power monotonicity for measures supported in `[-a, a]`
when `x a ≤ 1`. -/
theorem boundaryKernel_integral_power_mono {d : ℕ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    {x a : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (hxa : x * a ≤ 1)
    (hsupp : μ (Set.Icc (-a) a)ᶜ = 0)
    {v : Fin d → ℂ} (hv : IsUnitVec v)
    {C C' : Matrix (Fin d) (Fin d) ℂ} (hC : C.PosDef) (hC' : C'.PosDef) (hCC' : C ≤ C') :
    ∫ t, boundaryKernel t v (matRpow C x) ∂μ ≤ ∫ t, boundaryKernel t v (matRpow C' x) ∂μ :=
  PureBoundaryPower.boundaryKernel_integral_power_mono hx ha hxa hsupp hv hC hC' hCC'

/-- Full-dimensional two-slot monotonicity of `Tr(D^(q y / (2 z)) C^(s x / z) D^(q y / (2 z)))^z`
under `x (s / z) ≤ 1` and `y (q / z) ≤ 1`. -/
theorem sandwichedPowerFunctional_mono {d : ℕ}
    {s q z x y : ℝ} (hs : 0 ≤ s) (hq : 0 ≤ q) (hz : 0 < z) (hx : 0 < x) (hy : 0 < y)
    (hxa : x * (s / z) ≤ 1) (hyb : y * (q / z) ≤ 1)
    {C C' D D' : Matrix (Fin d) (Fin d) ℂ}
    (hC : C.PosDef) (hC' : C'.PosDef) (hCC' : C ≤ C')
    (hD : D.PosDef) (hD' : D'.PosDef) (hDD' : D ≤ D') :
    sandwichedPowerFunctional s q z x y C D ≤ sandwichedPowerFunctional s q z x y C' D' :=
  PureBoundaryPower.sandwichedPowerFunctional_mono
    hs hq hz hx hy hxa hyb hC hC' hCC' hD hD' hDD'

/-- Reparametrized two-slot monotonicity under `max(λ, 1 - λ) ≤ h z`. -/
theorem sandwichedPowerFunctional_mono_of_hz_ge_max {d : ℕ}
    {s z x y : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hz : 0 < z) (hx : 0 < x) (hy : 0 < y)
    (hhz :
      let q := 1 - s
      let h := 1 / (s * x + q * y)
      let lam := h * s * x
      max lam (1 - lam) ≤ h * z)
    {C C' D D' : Matrix (Fin d) (Fin d) ℂ}
    (hC : C.PosDef) (hC' : C'.PosDef) (hCC' : C ≤ C')
    (hD : D.PosDef) (hD' : D'.PosDef) (hDD' : D ≤ D') :
    sandwichedPowerFunctional s (1 - s) z x y C D ≤
      sandwichedPowerFunctional s (1 - s) z x y C' D' :=
  PureBoundaryPower.sandwichedPowerFunctional_mono_of_hz_ge_max
    hs0 hs1 hz hx hy hhz hC hC' hCC' hD hD' hDD'

/-- Qubit boundary second-derivative limit ratio lower bound for `|log L| ≥ 1`. -/
theorem qubitGradLimit_ratio_lower_bound {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {X L : ℝ} (hX : 0 ≤ X) (hsupp : ν (Set.Icc (-X) X)ᶜ = 0)
    (hL0 : 0 < L) (hlog : 1 ≤ |Real.log L|) :
    0 < qubitGradLimitM ν L ∧
      Real.exp (-2 * X) * (L ^ 2 * qubitGradLimitM ν L) / ((L - 1) ^ 2) ≤
        (qubitGradLimitB ν L) ^ 2 / qubitGradLimitM ν L :=
  PureBoundaryPower.qubitGradLimit_ratio_lower_bound hX hsupp hL0 hlog

/-- Out-of-range necessity theorem: whenever the pushforward measure `ν = (x ·)_# μ_P` assigns
positive mass outside `[-1, 1]`, there exist a nonzero integer `n` (`L = 2^n`) and rational weights
`p = 1 / (1 + k^2)` with strictly negative `2 × 2` second-derivative determinant `det B_p < 0`. -/
theorem out_of_range_exists_dyadic_negative_det
    {μ_P : Measure ℝ} [IsProbabilityMeasure μ_P]
    {M x : ℝ} (hM : 0 ≤ M) (hx : 0 < x)
    (hsupp : μ_P (Set.Icc (-M) M)ᶜ = 0)
    (hout :
      let ν := μ_P.map (fun t : ℝ => x * t)
      0 < ν (Set.Ioi (1 : ℝ)) ∨ 0 < ν (Set.Iio (-1 : ℝ))) :
    let ν := μ_P.map (fun t : ℝ => x * t)
    ∃ n : ℤ, n ≠ 0 ∧
      qubitGradLimitM ν ((2 : ℝ) ^ n) < (qubitGradLimitB ν ((2 : ℝ) ^ n)) ^ 2 ∧
      (qubitGradLimitMatrix ν ((2 : ℝ) ^ n)).det < 0 ∧
      ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k →
        (qubitGradMatrix ν ((2 : ℝ) ^ n) (1 / (1 + (k : ℝ) ^ 2))).det < 0 :=
  PureBoundaryPower.out_of_range_exists_dyadic_negative_det hM hx hsupp hout

/-- Explicit rational negative-determinant verification `det B_p = -91809 / 13456 < 0` for the
mixed negative measure `μ_P = (δ_{-1} + δ_{-1/2}) / 2` at `x = 2`, `L = 1 / 4`, `p = 1 / 101`. -/
theorem mixed_negative_measure_det_neg :
    let μ_P : Measure ℝ :=
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (-1 : ℝ) +
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (-1 / 2 : ℝ)
    let ν : Measure ℝ := μ_P.map (fun t : ℝ => (2 : ℝ) * t)
    (qubitGradMatrix ν (1 / 4 : ℝ) (1 / 101 : ℝ)).det = -91809 / 13456 ∧
      (qubitGradMatrix ν (1 / 4 : ℝ) (1 / 101 : ℝ)).det < 0 :=
  PureBoundaryPower.mixed_negative_measure_det_neg

/-- Explicit limit-free rational `2 × 2` positive-definite rank-one counterexample at the positive
endpoint (`μ_P = δ_1`, `x = 2`): `F(C'^2, D)^2 - F(C^2, D)^2 = -136392 / 349525 < 0`. -/
theorem positive_end_rootFidelity_counterexample :
    posEndC.PosDef ∧
    posEndC'.PosDef ∧
    posEndC ≤ posEndC' ∧
    (rootFidelity (matRpow posEndC' 2) sharedQubitD) ^ 2 -
      (rootFidelity (matRpow posEndC 2) sharedQubitD) ^ 2 = -136392 / 349525 ∧
    rootFidelity (matRpow posEndC' 2) sharedQubitD <
      rootFidelity (matRpow posEndC 2) sharedQubitD :=
  PureBoundaryPower.positive_end_rootFidelity_counterexample

/-- Explicit limit-free rational `2 × 2` positive-definite rank-one counterexample at the negative
endpoint (`μ_P = δ_{-1}`, `x = 2`):
`(Tr(C'^2 #_{1/2} D))^2 - (Tr(C^2 #_{1/2} D))^2 = -12705629790533766264 / 553686436222464843925 < 0`. -/
theorem negative_end_geomMeanTrace_counterexample :
    negEndC.PosDef ∧
    negEndC'.PosDef ∧
    negEndC ≤ negEndC' ∧
    (geomMeanTrace (matRpow negEndC' 2) sharedQubitD) ^ 2 -
      (geomMeanTrace (matRpow negEndC 2) sharedQubitD) ^ 2 =
        -12705629790533766264 / 553686436222464843925 ∧
    geomMeanTrace (matRpow negEndC' 2) sharedQubitD <
      geomMeanTrace (matRpow negEndC 2) sharedQubitD :=
  PureBoundaryPower.negative_end_geomMeanTrace_counterexample

/-! ## Pillar III: Dimension-Free Product Stability and Fourth-Order Pauli Qubit Asymptotics -/

/-- Dimension-free `1`-Lipschitz stability `|log Tr(exp X) - log Tr(exp Y)| ≤ ‖X - Y‖` for all
dimensions `d ≥ 1` and all Hermitian `X, Y ∈ Matrix (Fin d) (Fin d) ℂ`. -/
theorem abs_log_realTrace_matExp_sub_le {d : ℕ} (hd : 0 < d)
    {X Y : Matrix (Fin d) (Fin d) ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    |Real.log (realTrace (matExp X)) - Real.log (realTrace (matExp Y))| ≤ ‖X - Y‖ :=
  PureBoundaryPower.abs_log_realTrace_matExp_sub_le hd hX hY

/-- Dimension-free bilinear-cubic Strang-splitting operator-norm bound. -/
theorem norm_strang_matLog_sub_le {d : ℕ} {U V : Matrix (Fin d) (Fin d) ℂ}
    (hU : U.IsHermitian) (hV : V.IsHermitian)
    (hU_norm : ‖U‖ ≤ 1 / 10) (hV_norm : ‖V‖ ≤ 1 / 10) :
    ‖matLog (matExp (((1 / 2 : ℝ) : ℂ) • U) * matExp V * matExp (((1 / 2 : ℝ) : ℂ) • U)) -
        (U + V)‖ ≤
      430 * ‖U‖ * ‖V‖ * (‖U‖ + ‖V‖) :=
  PureBoundaryPower.norm_strang_matLog_sub_le hU hV hU_norm hV_norm

/-- Dimension-free upper sandwiched operator-norm error bound `O(min(a^2, b^2))`. -/
theorem sandwiched_log_error_bound {d : ℕ}
    {R s a b : ℝ} (hR : 0 < R) (hs0 : 0 < s) (hs1 : s < 1)
    (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hb : b ∈ Set.Ioc (0 : ℝ) 1)
    {H K : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (hK : K.IsHermitian)
    (hH_norm : ‖H‖ ≤ R / 2) (hK_norm : ‖K‖ ≤ R / 2) :
    let q := 1 - s
    let z := max (s / a) (q / b)
    ‖(z : ℂ) • matLog
        (matExp (((q / (2 * z) : ℝ) : ℂ) • K) *
          matExp (((s / z : ℝ) : ℂ) • H) *
          matExp (((q / (2 * z) : ℝ) : ℂ) • K)) -
        ((s : ℂ) • H + (q : ℂ) • K)‖ ≤
      sandwichedErrorConst R s * min (a ^ 2) (b ^ 2) :=
  PureBoundaryPower.sandwiched_log_error_bound hR hs0 hs1 ha hb hH hK hH_norm hK_norm

/-- Dimension-free lower operator-geometric-mean error bound `O(a b)`. -/
theorem opGeomMean_log_error_bound {d : ℕ}
    {R s a b : ℝ} (hR : 0 < R) (hs0 : 0 < s) (hs1 : s < 1)
    (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hb : b ∈ Set.Ioc (0 : ℝ) 1)
    {H K : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (hK : K.IsHermitian)
    (hH_norm : ‖H‖ ≤ R / 2) (hK_norm : ‖K‖ ≤ R / 2) :
    let q := 1 - s
    let T := s / a + q / b
    let θ := (q / b) / T
    ‖(T : ℂ) • matLog
        (opGeomMean (matExp ((a : ℂ) • H)) (matExp ((b : ℂ) • K)) θ) -
        ((s : ℂ) • H + (q : ℂ) • K)‖ ≤
      geomMeanErrorConst R s * (a * b) :=
  PureBoundaryPower.opGeomMean_log_error_bound hR hs0 hs1 ha hb hH hK hH_norm hK_norm

/-- Dimension-free asymmetric two-sided product/square stability sandwich for every functional
`ϕ_val ∈ [G_{s, a, b}(P, Q), F_{s, a, b}(P, Q)]`. -/
theorem dimension_free_asymmetric_product_stability {d : ℕ} (hd : 0 < d)
    {R s a b : ℝ} (hR : 0 < R) (hs0 : 0 < s) (hs1 : s < 1)
    (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hb : b ∈ Set.Ioc (0 : ℝ) 1)
    {P Q : Matrix (Fin d) (Fin d) ℂ} (hP : P.PosDef) (hQ : Q.PosDef)
    (hP_norm : ‖matLog P‖ ≤ R / 2) (hQ_norm : ‖matLog Q‖ ≤ R / 2)
    {ϕ_val : ℝ}
    (h_low : lowerGeomMeanTrace s a b P Q ≤ ϕ_val)
    (h_high : ϕ_val ≤ upperSandwichedTrace s a b P Q) :
    -(geomMeanErrorConst R s * (a * b)) ≤
        Real.log ϕ_val - Real.log (logEuclideanTrace s P Q) ∧
      Real.log ϕ_val - Real.log (logEuclideanTrace s P Q) ≤
        sandwichedErrorConst R s * min (a ^ 2) (b ^ 2) :=
  PureBoundaryPower.dimension_free_asymmetric_product_stability
    hd hR hs0 hs1 ha hb hP hQ hP_norm hQ_norm h_low h_high

/-- Hyperbolic closed form `L(ε) = 2 cosh(ε √(s^2 + (1 - s)^2))` for the Pauli log-Euclidean
baseline. -/
theorem pauli_logEuclidean_closed_form (s ε : ℝ) :
    realTrace (matExp (((s * ε : ℝ) : ℂ) • pauliZ + (((1 - s) * ε : ℝ) : ℂ) • pauliX)) =
      2 * Real.cosh (ε * Real.sqrt (s ^ 2 + (1 - s) ^ 2)) ∧
    logEuclideanTrace s (pauliP ε) (pauliQ ε) =
      2 * Real.cosh (ε * Real.sqrt (s ^ 2 + (1 - s) ^ 2)) :=
  PureBoundaryPower.pauli_logEuclidean_closed_form s ε

/-- Hyperbolic closed form `F(ε) = 2 cosh(z r_F(ε))` with `cosh r_F(ε) = cosh(u s ε) cosh(u q ε)`
for the Pauli upper sandwiched functional. -/
theorem pauli_upperSandwiched_closed_form
    {s a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ha : 0 < a) (hb : 0 < b) (ε : ℝ) :
    let q := 1 - s
    let z := max (s / a) (q / b)
    let u := 1 / z
    let r_F := arcosh (Real.cosh (u * s * ε) * Real.cosh (u * q * ε))
    Real.cosh r_F = Real.cosh (u * s * ε) * Real.cosh (u * q * ε) ∧
      upperSandwichedTrace s a b (pauliP ε) (pauliQ ε) = 2 * Real.cosh (z * r_F) :=
  PureBoundaryPower.pauli_upperSandwiched_closed_form hs0 hs1 ha hb ε

/-- Exact hyperbolic sine interpolation closed form
`P(ε)^a #_θ Q(ε)^b = (sinh((1 - θ) r_G) P(ε)^a + sinh(θ r_G) Q(ε)^b) / sinh r_G` (`ε ≠ 0`). -/
theorem pauli_opGeomMean_closed_form
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (θ : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    let r_G := arcosh (Real.cosh (a * ε) * Real.cosh (b * ε))
    0 < r_G ∧
      Real.cosh r_G = Real.cosh (a * ε) * Real.cosh (b * ε) ∧
      opGeomMean (matRpow (pauliP ε) a) (matRpow (pauliQ ε) b) θ =
        ((Real.sinh ((1 - θ) * r_G) / Real.sinh r_G : ℝ) : ℂ) • matRpow (pauliP ε) a +
        ((Real.sinh (θ * r_G) / Real.sinh r_G : ℝ) : ℂ) • matRpow (pauliQ ε) b :=
  PureBoundaryPower.pauli_opGeomMean_closed_form ha hb θ hε

/-- Hyperbolic closed form `G(ε) = 2 cosh(T arcosh c_G(ε))` for the Pauli lower geometric-mean
functional (`ε ≠ 0`). -/
theorem pauli_lowerGeomMean_closed_form
    {s a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ha : 0 < a) (hb : 0 < b) {ε : ℝ} (hε : ε ≠ 0) :
    let q := 1 - s
    let T := s / a + q / b
    let θ := (q / b) / T
    let r_G := arcosh (Real.cosh (a * ε) * Real.cosh (b * ε))
    let c_G := (Real.sinh ((1 - θ) * r_G) * Real.cosh (a * ε) +
        Real.sinh (θ * r_G) * Real.cosh (b * ε)) / Real.sinh r_G
    1 ≤ c_G ∧
      lowerGeomMeanTrace s a b (pauliP ε) (pauliQ ε) = 2 * Real.cosh (T * arcosh c_G) :=
  PureBoundaryPower.pauli_lowerGeomMean_closed_form hs0 hs1 ha hb hε

/-- Exact sharp fourth-order upper asymptotic limit
`(log F(ε) - log L(ε)) / ε^4 → (1 / 6) u^2 s^2 q^2 = (1 / 6) min(q^2 a^2, s^2 b^2)` as `ε → 0`. -/
theorem tendsto_pauli_upper_fourth_order
    {s a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ha : 0 < a) (hb : 0 < b) :
    let q := 1 - s
    let z := max (s / a) (q / b)
    let u := 1 / z
    (1 / 6 : ℝ) * u ^ 2 * s ^ 2 * q ^ 2 = (1 / 6 : ℝ) * min (q ^ 2 * a ^ 2) (s ^ 2 * b ^ 2) ∧
      Tendsto (fun ε : ℝ =>
        (Real.log (upperSandwichedTrace s a b (pauliP ε) (pauliQ ε)) -
          Real.log (logEuclideanTrace s (pauliP ε) (pauliQ ε))) / ε ^ 4)
        (𝓝[≠] (0 : ℝ)) (𝓝 ((1 / 6 : ℝ) * u ^ 2 * s ^ 2 * q ^ 2)) ∧
      Tendsto (fun ε : ℝ =>
        (Real.log (upperSandwichedTrace s a b (pauliP ε) (pauliQ ε)) -
          Real.log (logEuclideanTrace s (pauliP ε) (pauliQ ε))) / ε ^ 4)
        (𝓝[>] (0 : ℝ)) (𝓝 ((1 / 6 : ℝ) * u ^ 2 * s ^ 2 * q ^ 2)) :=
  PureBoundaryPower.tendsto_pauli_upper_fourth_order hs0 hs1 ha hb

/-- Exact sharp fourth-order lower asymptotic limit
`(log G(ε) - log L(ε)) / ε^4 → -(1 / 3) s (1 - s) a b` as `ε → 0`. -/
theorem tendsto_pauli_lower_fourth_order
    {s a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun ε : ℝ =>
      (Real.log (lowerGeomMeanTrace s a b (pauliP ε) (pauliQ ε)) -
        Real.log (logEuclideanTrace s (pauliP ε) (pauliQ ε))) / ε ^ 4)
      (𝓝[≠] (0 : ℝ)) (𝓝 (-(1 / 3 : ℝ) * s * (1 - s) * a * b)) ∧
    Tendsto (fun ε : ℝ =>
      (Real.log (lowerGeomMeanTrace s a b (pauliP ε) (pauliQ ε)) -
        Real.log (logEuclideanTrace s (pauliP ε) (pauliQ ε))) / ε ^ 4)
      (𝓝[>] (0 : ℝ)) (𝓝 (-(1 / 3 : ℝ) * s * (1 - s) * a * b)) :=
  PureBoundaryPower.tendsto_pauli_lower_fourth_order hs0 hs1 ha hb

end PureBoundaryPower.Master
