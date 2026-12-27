import NxZeroTape

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition
open NonorthogonalBalancing SupportCompletion CentralTargetRates Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {m l b g s t K : ℕ} {D T I J : Type}
    [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
    {P Y : T → Sq D} {μ ρ α r δ τ : ℝ}
local notation "W" => Fin m → D
local notation "Side" => Fin b → D
local notation "E" => Space m D Unit
local notation "R" => (1:Sq Unit)

theorem zero_action (F : CPTPMap I J) (A : Sq I) (P : Sq J)
    (h : ∀ k, P * F.kraus k * A = F.kraus k * A) :
    P * F.apply A = F.apply A := by
  rw [CPTPMap.apply,CPMap.apply,Matrix.mul_sum]
  exact sum_congr rfl fun k _ => by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h]

theorem SuppliedAt.realize [Nonempty D] (h : SuppliedAt P Y m l b g)
    (hy : ∀ i, IsQuantumState (Y i)) :
    ∃ (F : CPTPMap (Space m D Side) W) (B : T → CPTPMap E E),
      (∀ i, KrausDegree g (B i).toCPMap) ∧
      (∀ i, goodAt l (P i) (SuperMat m D Unit Unit (B i).toLinearMap)) ∧
      ∀ (i : T) (A : Sq W), (B i).apply (A ⊗ₖ R) =
        F.apply (A ⊗ₖ tensorPowerMat (Y i) b) ⊗ₖ R := by
  obtain ⟨F,hg,hf⟩ := h
  choose B hd hb using fun i => degree_plain hg (tensorPowerMat_isQuantumState (hy i) b)
  refine ⟨F,B,hd,?_,hb⟩
  intro i A ha
  rw [action_recover]
  change ManySpace m Unit (P i) * (B i).apply _ = (B i).apply _
  rw [hb,← mul_kronecker_mul,Matrix.one_mul]
  exact congrArg (· ⊗ₖ R) (zero_action F _ _ (fun k => hf k i A ha))

def SharedSmall (P : T → Sq D) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop, ∀ l : ℕ, (l:ℝ) ≤ δ*m →
    ∃ (g : ℕ) (F : CPTPMap (Space m D Unit) (Space m D Unit)),
      (g:ℝ) ≤ ρ*m ∧ KrausDegree g F.toCPMap ∧
      ∀ i, goodAt l (P i) (SuperMat m D Unit Unit F.toLinearMap)

theorem SharedSmall.supplied (h : SharedSmall P) (Y : T → Sq D) :
    Supplied P Y := by
  intro ρ hr
  obtain ⟨δ,hd,hw⟩ := h ρ hr
  refine ⟨δ,hd,?_⟩
  filter_upwards [hw] with m hm
  intro l hl
  obtain ⟨g,F,hg,hdg,hf⟩ := hm l hl
  exact ⟨0,g,by positivity,hg,zero_relabel F hdg hf Y⟩

variable [Fintype T] [DecidableEq T] [Nonempty T] [Nonempty D]

theorem supplied_of_shared (hp : ∀ i, (P i)ᴴ = P i)
    (he : ∀ i, P i * P i = P i) (hy : ∀ i, IsQuantumState (Y i))
    (hv : ∀ i, P i * Y i = Y i)
    (h : ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] (f : S → T),
      Function.Injective f → ∀ x : D → ℂ, x ≠ 0 → (∀ i, P (f i) *ᵥ x = x) →
      SharedSmall (P ∘ f)) :
    Supplied P Y :=
  supplied_of_common hp he hy hv (fun S _ _ _ f hf x hx h' =>
    (h S f hf x hx h').supplied (Y ∘ f))

end NoncommutingTargetRates
