import NxIndBase
import NxZero
import NxHighUnits

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing
open SupportCompletion CentralTargetRates SymmetricCondition Filter
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {m n s g l : ℕ} {D T U Q : Type}
    [Fintype D] [DecidableEq D] [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    {P V Y : T → Sq D} {W : T → Sq (U ⊕ Q)} {u : U} {ρ r : ℝ}

def IndPlain (V : T → Sq D) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop, ∀ l : ℕ, (l:ℝ) ≤ δ*m →
    PlainAt V m l ⌊ρ*m⌋₊

def IndRot (u : U) (W : T → Sq (U ⊕ Q)) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop, ∀ l : ℕ, (l:ℝ) ≤ δ*m →
    RotAt u W m l ⌊ρ*m⌋₊

theorem ind_empty [IsEmpty T] (V : T → Sq D) : IndPlain V := by
  intro ρ _
  refine ⟨1,one_pos,Eventually.of_forall (fun m l _ => ?_)⟩
  refine ⟨CPTPMap.id _,fun k => ?_,fun i => isEmptyElim i⟩
  change (1:Sq (Fin m → D)) ∈ degreeSpace D m _
  rw [← slotEmbed_one ∅]
  exact slotEmbed_mem _ (by simp) _

theorem ind_common (u : U) (h : HighPair (FloorP U Q) W) :
    ∃ x : (U ⊕ Q) → ℂ, x ≠ 0 ∧ ∀ i, W i *ᵥ x = x := by
  let a : U ⊕ Q := .inl u
  let x : (U ⊕ Q) → ℂ := Pi.single a 1
  refine ⟨FloorP U Q *ᵥ x,?_,fun i => by rw [mulVec_mulVec,h.common]⟩
  intro he
  have hz := congrFun he a
  simp [x,a] at hz

variable [Fintype T] [DecidableEq T] [Nonempty T]

omit [DecidableEq T] in
theorem ind_uniform (p : T → ℕ → ℕ → Prop)
    (h : ∀ i, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop, ∀ l : ℕ, (l:ℝ) ≤ δ*m → p i m l) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop, ∀ l : ℕ, (l:ℝ) ≤ δ*m → ∀ i, p i m l := by
  choose t ht hw using h
  obtain ⟨a,_,ha⟩ := exists_min_image univ t univ_nonempty
  refine ⟨t a,ht a,?_⟩
  filter_upwards [eventually_all.mpr hw] with m hm
  exact fun l hl i => hm i l (hl.trans
    (mul_le_mul_of_nonneg_right (ha i (mem_univ _)) (Nat.cast_nonneg _)))

theorem ind_rot (step : Step) (u : U) (h : HighPair (FloorP U Q) W)
    (hi : ∀ x, (∀ i, W i *ᵥ x = x) → FloorP U Q *ᵥ x = x)
    (hc : ∀ a : T, IndPlain (fun i : DropRow a => W i.val)) :
    IndRot u W := by
  apply step U Q T u W h hi
  intro r hr
  obtain ⟨τ,ht,hw⟩ := ind_uniform
    (fun a n l => PlainAt (fun i : DropRow a => W i.val) n l ⌊r*n⌋₊)
    (fun a => hc a r hr)
  refine ⟨τ,ht,?_⟩
  filter_upwards [hw] with n hn
  intro l hl a
  obtain ⟨F,hg,hf⟩ := hn l hl a
  exact ⟨F,hg,fun k i hi => hf ⟨i,hi⟩ k⟩

end NoncommutingTargetRates
