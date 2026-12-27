import OrbitConversion

/-! A family can be emitted together with fewer than t replacement states.
Every reserved output increases the input allowance by one. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped Kronecker
variable {ι I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] {Y B : ι → Sq I} {A A' : ι → Sq J} {U : ι → Sq K}
    {t n : ℕ} {a : ℝ}

theorem RowEmission.post_exact (p : RowEmission Y n A) (q : Exact A U) :
    RowEmission Y n U := by
  obtain ⟨c,hc,Φ,f⟩ := p
  obtain ⟨Ψ,g⟩ := q
  refine ⟨c,hc,Ψ.comp Φ,fun i => ?_⟩
  rw [CPTPMap.comp_apply,← g]
  have e := congrArg Ψ.apply (f i)
  change Ψ.apply ((c:ℂ) • Φ.apply _) = _ at e
  rw [CPTPMap.apply_smul] at e
  exact e

theorem RowEmission.pad_le (p : RowEmission Y n A) (hy : ∀ i, IsQuantumState (Y i))
    {m : ℕ} (le : n ≤ m) : RowEmission Y m A := by
  induction le with
  | refl => exact p
  | step _ ih => exact ih.pad hy

def ReserveEmission (Y B : ι → Sq I) (t n : ℕ) (A : ι → Sq J) : Prop :=
  ∀ s : ℕ, s < t → RowEmission Y (n+s) (fun i => A i ⊗ₖ tensorPowerMat (B i) s)

namespace ReserveEmission

theorem of_full (hy : ∀ i, IsQuantumState (Y i)) (hb : ∀ i, IsQuantumState (B i))
    (p : RowEmission Y n (fun i => A i ⊗ₖ tensorPowerMat (B i) (t-1))) :
    ReserveEmission Y B t n A := by
  intro s hs
  exact (p.post_exact (exact_kron (exact_id A)
    (discard_power B (fun i => (hb i).2) (show s ≤ t-1 by omega)))).pad_le hy
      (Nat.le_add_right _ _)

theorem release (p : ReserveEmission Y B t n A) (ht : 0 < t) : RowEmission Y n A := by
  have v := p 0 ht
  rw [Nat.add_zero] at v
  exact v.post_exact (exact_drop A (fun i => tensorPowerMat (B i) 0)
    (fun i => by rw [tensorPowerMat_trace,pow_zero]))

theorem congr (p : ReserveEmission Y B t n A) (e : ∀ i, A i = A' i) :
    ReserveEmission Y B t n A' := by
  rwa [← funext e]

theorem add (p : ReserveEmission Y B t n A) (q : ReserveEmission Y B t n A') :
    ReserveEmission Y B t n (fun i => A i + A' i) := by
  intro s hs
  refine ((p s hs).add (q s hs)).congr fun i => ?_
  rw [add_kronecker]

theorem scale (p : ReserveEmission Y B t n A) (ha : 0 ≤ a) :
    ReserveEmission Y B t n (fun i => a • A i) := by
  intro s hs
  refine ((p s hs).scale ha).congr fun i => ?_
  rw [smul_kronecker]

theorem rearrange (p : ReserveEmission Y B t n A) (e : K ≃ J) :
    ReserveEmission Y B t n (fun i => (A i).submatrix e e) := by
  intro s hs
  exact (p s hs).rearrange (e.prodCongr (Equiv.refl _))

end ReserveEmission

/-- Appending this block is possible while retaining all reserve choices. -/
def ReserveStep (Y B : ι → Sq I) (t k : ℕ) (A : ι → Sq J) : Prop :=
  ∀ ⦃L : Type⦄ [Fintype L] [DecidableEq L] {m : ℕ} {M : ι → Sq L},
    ReserveEmission Y B t m M → ReserveEmission Y B t (m+k) (fun i => M i ⊗ₖ A i)

namespace ReserveStep

theorem prepend (q : ReserveStep Y B t n A) {m : ℕ} (p : ReserveEmission Y B t m U) :
    ReserveEmission Y B t (m+n) (fun i => A i ⊗ₖ U i) := by
  refine ((q p).rearrange (Equiv.prodComm J K)).congr fun i => ?_
  ext x y : 1
  exact mul_comm _ _

theorem congr (p : ReserveStep Y B t n A) (e : ∀ i, A i = A' i) :
    ReserveStep Y B t n A' := by
  rwa [← funext e]

theorem add (p : ReserveStep Y B t n A) (q : ReserveStep Y B t n A') :
    ReserveStep Y B t n (fun i => A i + A' i) := by
  intro L _ _ m M v
  refine ((p v).add (q v)).congr fun i => ?_
  rw [kronecker_add]

theorem scale (p : ReserveStep Y B t n A) (ha : 0 ≤ a) :
    ReserveStep Y B t n (fun i => a • A i) := by
  intro L _ _ m M v
  refine ((p v).scale ha).congr fun i => ?_
  rw [kronecker_smul]

theorem rearrange (p : ReserveStep Y B t n A) (e : K ≃ J) :
    ReserveStep Y B t n (fun i => (A i).submatrix e e) := by
  intro L _ _ m M v
  exact (p v).rearrange ((Equiv.refl L).prodCongr e)

theorem kron (p : ReserveStep Y B t n A) {k : ℕ} (q : ReserveStep Y B t k U) :
    ReserveStep Y B t (n+k) (fun i => A i ⊗ₖ U i) := by
  intro L _ _ m M v
  rw [← Nat.add_assoc]
  refine ((q (p v)).rearrange (Equiv.prodAssoc L J K).symm).congr fun i => ?_
  ext x y : 1
  exact mul_assoc _ _ _

end ReserveStep
end QuantumCommon
