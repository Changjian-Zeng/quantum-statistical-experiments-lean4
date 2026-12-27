import NxZeroSmall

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

def SuppliedCommon (P Y : T → Sq D) : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] (f : S → T),
    Function.Injective f → ∀ x : D → ℂ, x ≠ 0 → (∀ i, P (f i) *ᵥ x = x) →
    Supplied (P ∘ f) (Y ∘ f)

omit [DecidableEq D] in
theorem zero_drop (hy : ∀ i, IsQuantumState (Y i)) (hv : ∀ i, P i * Y i = Y i)
    (hz : ∀ x, (∀ i, P i *ᵥ x = x) → x = 0) (a : T) : Nonempty (DropRow a) := by
  by_contra hn
  have hf : ∀ i : T, i = a := fun i => by_contra fun h => hn ⟨⟨i,h⟩⟩
  have he : Y a = 0 := by
    apply Matrix.mulVec_injective
    funext x
    rw [Matrix.zero_mulVec]
    exact hz _ (fun i => by rw [hf i,mulVec_mulVec,hv])
  have hu := (hy a).2
  rw [he,trace_zero] at hu
  exact zero_ne_one hu

omit [Fintype D] [DecidableEq D] in
theorem zero_drop_size {S : Type} [Fintype S] [DecidableEq S] (a : S) :
    Fintype.card (DropRow a) < Fintype.card S :=
  Fintype.card_lt_of_injective_not_surjective (Subtype.val : DropRow a → S)
    Subtype.val_injective (fun h => by obtain ⟨j,hj⟩ := h a; exact j.property hj)

variable [Nonempty D]

theorem zero_induction (hp : ∀ i, (P i)ᴴ = P i)
    (he : ∀ i, P i * P i = P i) (hy : ∀ i, IsQuantumState (Y i))
    (hv : ∀ i, P i * Y i = Y i)
    (h : SuppliedCommon P Y) (n : ℕ) :
    ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S], Fintype.card S = n →
      ∀ f : S → T, Function.Injective f → Supplied (P ∘ f) (Y ∘ f) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S _ _ _ hs f hf
    by_cases hz : ∀ x, (∀ i, P (f i) *ᵥ x = x) → x = 0
    · refine zero_small (P := P ∘ f) (Y := Y ∘ f) (fun i => hp (f i)) (fun i => he (f i))
        (fun i => hy (f i)) (fun i => hv (f i)) hz ?_
      intro a
      let : Nonempty (DropRow a) := zero_drop (P := P ∘ f) (Y := Y ∘ f)
        (fun i => hy (f i)) (fun i => hv (f i)) hz a
      exact ih _ ((zero_drop_size a).trans_eq hs) (DropRow a) rfl
        (f ∘ Subtype.val) (hf.comp Subtype.val_injective)
    push Not at hz
    obtain ⟨x,hx,hne⟩ := hz
    exact h S f hf x hne hx

variable [Fintype T] [DecidableEq T] [Nonempty T]

theorem supplied_of_common (hp : ∀ i, (P i)ᴴ = P i)
    (he : ∀ i, P i * P i = P i) (hy : ∀ i, IsQuantumState (Y i))
    (hv : ∀ i, P i * Y i = Y i) (h : SuppliedCommon P Y) :
    Supplied P Y :=
  zero_induction hp he hy hv h _ T rfl id Function.injective_id

end NoncommutingTargetRates
