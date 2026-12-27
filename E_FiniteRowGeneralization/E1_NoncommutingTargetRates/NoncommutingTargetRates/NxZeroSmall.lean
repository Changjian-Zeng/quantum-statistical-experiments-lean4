import NxZeroStage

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
variable [Fintype T] [DecidableEq T] [Nonempty T] [Nonempty D]

omit [DecidableEq T] [Nonempty D] in
theorem zero_uniform (hy : ∀ i, IsQuantumState (Y i)) (hr : 0 < r)
    (h : ∀ a : T, Supplied (fun i : DropRow a => P i.val) (fun i => Y i.val)) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ m : ℕ in atTop, ∀ l : ℕ, (l:ℝ) ≤ τ*m →
      ∀ a : T, SuppliedAt (fun i : DropRow a => P i.val)
        (fun i => Y i.val) m l ⌊r*m⌋₊ ⌊r*m⌋₊ := by
  choose t ht hw using fun a => h a r hr
  obtain ⟨a,_,ha⟩ := exists_min_image univ t univ_nonempty
  refine ⟨t a,ht a,?_⟩
  filter_upwards [eventually_all.mpr hw] with m hm
  intro l hl i
  have hl' := hl.trans (mul_le_mul_of_nonneg_right (ha i (mem_univ _)) (Nat.cast_nonneg _))
  obtain ⟨b,g,hb,hg,hf⟩ := hm i l hl'
  exact hf.pad (fun j => hy j.val) (Nat.le_floor hb) (Nat.le_floor hg)

theorem zero_small (hp : ∀ i, (P i)ᴴ = P i)
    (he : ∀ i, P i * P i = P i) (hy : ∀ i, IsQuantumState (Y i))
    (hv : ∀ i, P i * Y i = Y i)
    (hz : ∀ x, (∀ i, P i *ᵥ x = x) → x = 0)
    (h : ∀ a : T, Supplied (fun i : DropRow a => P i.val) (fun i => Y i.val)) :
    Supplied P Y := by
  obtain ⟨μ,hu,hu',hμ⟩ := exclusion_gap P hp he hz
  intro ρ hr
  obtain ⟨α,r,_,_,_,hr',_,ha⟩ := alpha_parameters (Fintype.card D) (Fintype.card T)
    Fintype.card_pos hu (le_refl 0) hr
  obtain ⟨τ,ht,hw⟩ := zero_uniform hy hr' h
  obtain ⟨δ,hd,hd',hdw⟩ := ha τ ht
  refine ⟨δ,hd,?_⟩
  filter_upwards [hw,hdw] with m hm hdw'
  intro l hl
  have hl' := hl.trans (mul_le_mul_of_nonneg_right hd'.le (Nat.cast_nonneg _))
  have ht' := hdw' l hl
  have hg : (⌊r*m⌋₊:ℝ) ≤ r*m := Nat.floor_le (by positivity)
  obtain ⟨hb,hg'⟩ := ht'.supply hg hg
  exact ⟨_,_,hb,hg',zero_step hp he hy hv hu hu' hμ (ht'.supplied hg hg) (hm l hl')⟩

end NoncommutingTargetRates
