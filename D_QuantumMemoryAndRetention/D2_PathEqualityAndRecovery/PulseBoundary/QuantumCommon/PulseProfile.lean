import QuantumCommon.PulseFactor
import QuantumCommon.PulseReturnData
import QuantumCommon.PulseWordOne

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator Kronecker
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {H L : PulseSpace ι κ} {Ω : Set ℂ} {F : ℂ → PulseSpace ι κ}
  {X : ℝ → Matrix ι ι ℂ} {Y : ℝ → Matrix κ κ ℂ}


variable {I τ : Type} [Fintype τ] [DecidableEq τ]
    {P : I → Matrix ι ι ℂ} {Q : I → Matrix κ κ ℂ}
    {z : ℂ} {W : ℝ → Matrix τ τ ℂ} {ω : Matrix τ τ ℂ}
    {ρ : Matrix ι ι ℂ} {σ : Matrix κ κ ℂ}


variable {K : CPTPMap (ι × τ) (κ × τ)} {D : Matrix τ τ ℂ}
  {T : ℂ → Fin K.krausLen → Matrix (κ × τ) (ι × τ) ℂ}
  {Λ : Set ℂ}

open Complex.HadamardThreeLines
variable {A : ℂ → Matrix ι ι ℂ} {B : ℂ → Matrix κ κ ℂ} {C : ℂ → Matrix τ τ ℂ}
  {M : Matrix ι ι ℂ} {N : Matrix κ κ ℂ}
variable {a : I} {i : ℂ → I} {r : ℂ → ℝ}
structure PulseSchedule (a : I) (i : ℂ → I) (r : ℂ → ℝ) : Prop where
  range : ∀ z : ℂ, z.re = 1 → r z ∈ Set.Icc (0:ℝ) 1
  cover : ∀ j, j ≠ a → ∃ u : ℝ, i (1+u*Complex.I) = j ∧ 0 < r (1+u*Complex.I)

structure PulseProfile (Ω : Set ℂ) (a : I) (i : ℂ → I) (r : ℂ → ℝ)
    (P : I → Matrix ι ι ℂ) (A : ℂ → Matrix ι ι ℂ) (M : Matrix ι ι ℂ) : Prop where
  pos : ∀ j, (P j).PosDef
  factor : PulseFactor Ω A M
  edge : ∀ z : ℂ, z.re = 1 →
    A z * (A z)ᴴ = pulseMean (P a) (P (i z)) (r z)
  tip : ∃ R : ℝ → Matrix ι ι ℂ, AnalyticAt ℝ R 0 ∧ ∀ᶠ t : ℝ in atTop,
    exp (-(t*Complex.I/2) • CFC.log (P a)) * A (t*Complex.I) =
      R (Real.exp (-Real.pi*t/2))

theorem pulse_profile_tip
    (hp : PulseProfile Ω a i r P A M) (hq : PulseProfile Ω a i r Q B N) :
    ∃ R : ℝ → PulseSpace ι κ, AnalyticAt ℝ R 0 ∧ ∀ᶠ t : ℝ in atTop,
      pulseBaseline (CFC.log (P a),CFC.log (Q a)) (fun z => (A z,B z)) (t*Complex.I) =
        R (Real.exp (-Real.pi*t/2)) := by
  obtain ⟨R,hr,he⟩ := hp.tip
  obtain ⟨S,hr',he'⟩ := hq.tip
  refine ⟨fun t => (R t,S t),hr.prod hr',?_⟩
  filter_upwards [he,he'] with t ht ht'
  let := NormedAlgebra.restrictScalars ℚ ℂ (Matrix ι ι ℂ)
  let := NormedAlgebra.restrictScalars ℚ ℂ (Matrix κ κ ℂ)
  apply Prod.ext
  · simp only [pulseBaseline,Prod.fst_mul,Prod.fst_exp]
    exact ht
  · simp only [pulseBaseline,Prod.snd_mul,Prod.snd_exp]
    exact ht'

theorem pulse_profile_rows (ho : verticalStrip 0 1 ⊆ Ω)
    (hs : PulseSchedule a i r)
    (hp : PulseProfile Ω a i r P A M) (hq : PulseProfile Ω a i r Q B N) :
    pulsePresented Ω (CFC.log (P a),CFC.log (Q a))
      (pulseBaseline (CFC.log (P a),CFC.log (Q a)) (fun z => (A z,B z))) P Q := by
  apply pulse_path a hp.pos hq.pos
  intro j hj
  obtain ⟨u,he,hr⟩ := hs.cover j hj
  refine ⟨u,_,pulse_good_of_continuous ho
    (hp.factor.regular.continuous.prodMk hq.factor.regular.continuous) hr ?_⟩
  have hz : (1+(u:ℂ)*Complex.I).re = 1 := by simp
  have hx := hp.edge _ hz
  have hy := hq.edge _ hz
  rw [he] at hx hy
  exact Prod.ext hx hy

end QuantumCommon
