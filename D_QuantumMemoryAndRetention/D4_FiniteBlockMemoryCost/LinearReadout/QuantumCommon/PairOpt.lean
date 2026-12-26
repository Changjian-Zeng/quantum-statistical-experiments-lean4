import QuantumCommon.PairFlag
import QuantumCommon.ActiveUpperClassical
import QuantumCommon.PolarBinary

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {h k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Fin h → Matrix ι ι ℂ}

/-- A single auxiliary and a single scheme for the entire family.
The returned state includes the auxiliary, in product form. -/
def optionalFamily (k : ℕ) (A : Fin h → Matrix ι ι ℂ) : Prop :=
  ∃ a, ∃ D : QuantumCat.Experiment h a, QuantumCat.IsPairwiseNonOrthogonal D ∧
    ViaMemory k (fun i => A i ⊗ₖ D i) (fun i => A i ⊗ₖ D i)

theorem optionalFamily_two (k : ℕ) (X : Fin 2 → Matrix ι ι ℂ) :
    optionalFamily k X ↔ optionalDelivery k X := Iff.rfl

variable [Nonempty ι]

theorem optionalFamily.restrict (ha : ∀ i, (A i).PosSemidef) (hm : optionalFamily k A)
    (f : Fin 2 → Fin h) : ViaMemory k (fun t => A (f t)) (fun t => A (f t)) := by
  obtain ⟨a,D,hd,hg⟩ := hm
  have : Nonempty (Fin a) := ⟨⟨0,hd.1⟩⟩
  apply (binary_optional_iff (fun t => ha (f t))).mp
  refine ⟨a,fun t => D (f t),⟨hd.1,fun t => hd.2.1 (f t),fun i j => hd.2.2 (f i) (f j)⟩,?_⟩
  obtain ⟨Φ,hr,hΦ⟩ := (memory_rank_iff _ _ _).mp hg
  exact (memory_rank_iff _ _ _).mpr ⟨Φ,hr,fun t => hΦ (f t)⟩

variable [NeZero h]

/-- The same diagonal auxiliary works for every system with h labels.
Each column asks for at most two system rows. -/
theorem pairFlag_assemble (ha : ∀ i, (A i).PosSemidef)
    (hm : ∀ f : Fin 2 → Fin h, ViaMemory k (fun t => A (f t)) (fun t => A (f t))) :
    ViaMemory k (fun i => A i ⊗ₖ diagonal (pairFlag i))
      (fun i => A i ⊗ₖ diagonal (pairFlag i)) := by
  let e := Fintype.equivFin ι
  let X := fun i => reindex e e (A i)
  have hx (i) : (X i).PosSemidef := (ha i).submatrix e.symm
  have : NeZero (Fintype.card ι) := ⟨Fintype.card_pos.ne'⟩
  rw [memory_rank_iff,rankExact_reindex (e.prodCongr (Equiv.refl (Fin (h*h))))]
  apply (memory_rank_iff k (fun i => X i ⊗ₖ diagonal (pairFlag i))
    (fun i => X i ⊗ₖ diagonal (pairFlag i))).mp
  apply (active_upper_columns_psd hx pairFlag_nonneg).mpr
  intro j
  obtain ⟨f,hf⟩ := pairFlag_cover j
  have ht := hm f
  rw [memory_rank_iff,rankExact_reindex e] at ht
  obtain ⟨Φ,hr,hΦ⟩ := ht
  apply (memory_rank_iff _ _ _).mpr
  refine ⟨Φ,hr,?_⟩
  intro i
  obtain ⟨t,he⟩ := hf i.val i.property
  change _ = X i.val
  have hh : Φ.apply (X (f t)) = X (f t) := hΦ t
  rw [he] at hh
  exact hh

/-- Optimizing over arbitrary auxiliary dimensions, states and
instruments reduces exactly to testing all binary subfamilies. -/
theorem optionalFamily_iff (ha : ∀ i, (A i).PosSemidef) :
    optionalFamily k A ↔
      ∀ f : Fin 2 → Fin h, ViaMemory k (fun t => A (f t)) (fun t => A (f t)) :=
  ⟨optionalFamily.restrict ha,fun hm =>
    ⟨h*h,fun i => diagonal (pairFlag i),pairFlag_valid,pairFlag_assemble ha hm⟩⟩

theorem optionalFamily_fixed (ha : ∀ i, (A i).PosSemidef) :
    optionalFamily k A ↔ ViaMemory k (fun i => A i ⊗ₖ diagonal (pairFlag i))
      (fun i => A i ⊗ₖ diagonal (pairFlag i)) :=
  ⟨fun hm => pairFlag_assemble ha (hm.restrict ha),fun hm =>
    ⟨h*h,fun i => diagonal (pairFlag i),pairFlag_valid,hm⟩⟩

theorem optionalFamily_power_mono {m n : ℕ} (ha : ∀ i, (A i).PosSemidef) (hmn : m ≤ n)
    (hm : optionalFamily k (fun i => tensorPowerMat (A i) n)) :
    optionalFamily k (fun i => tensorPowerMat (A i) m) := by
  apply (optionalFamily_iff (fun i => tensorPowerMat_posSemidef (ha i) m)).mpr
  intro f
  exact binary_power_mono (fun t => ha (f t)) hmn
    (hm.restrict (fun i => tensorPowerMat_posSemidef (ha i) n) f)

end QuantumCommon
