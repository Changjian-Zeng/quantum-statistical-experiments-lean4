import ActualMoments
import FormConclusion

noncomputable section
namespace PeakForms
open Matrix QuantumCommon QCert BlockDiagMemory CongruentForms
set_option maxHeartbeats 1200000

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ} {I : Type*} [Fintype I]

def pairedEntry (A : Sq (Fin n → D)) (t : ↥(typeSet (D × D) n)) : ℂ :=
  A (Prod.fst ∘ reprWord t) (Prod.snd ∘ reprWord t)

theorem paired_extract (A : Sq (Fin n → D))
    (fixed : ∀ (σ : Equiv.Perm (Fin n)) x y, A (x ∘ σ) (y ∘ σ) = A x y)
    (x y : Fin n → D) (t : ↥(typeSet (D × D) n))
    (ht : t.val = wordType (fun i => (x i,y i))) : pairedEntry A t = A x y := by
  obtain ⟨σ,h⟩ := word_permutation ((repr_type t).trans ht).symm
  rw [pairedEntry,h]
  exact fixed σ x y

theorem orbit_linear {M : I → Sq (Fin n → D)} (lin : LinearIndependent ℂ M)
    (fixed : ∀ i (σ : Equiv.Perm (Fin n)) x y, M i (x ∘ σ) (y ∘ σ) = M i x y) :
    LinearIndependent ℂ (fun i => pairedEntry (M i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro w hw
  apply Fintype.linearIndependent_iff.mp lin w
  ext x y : 1
  let z := fun i => (x i,y i)
  let t : ↥(typeSet (D × D) n) := ⟨wordType z,Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩⟩
  have e (i : I) : pairedEntry (M i) t = M i x y :=
    paired_extract (M i) (fixed i) x y t rfl
  simpa only [Finset.sum_apply,Pi.smul_apply,e,Pi.zero_apply,Matrix.sum_apply,
    Matrix.smul_apply,Matrix.zero_apply] using congrFun hw t

omit [DecidableEq D] in
theorem orbit_bound {M : I → Sq (Fin n → D)} (lin : LinearIndependent ℂ M)
    (fixed : ∀ i (σ : Equiv.Perm (Fin n)) x y, M i (x ∘ σ) (y ∘ σ) = M i x y) :
    Fintype.card I ≤ (n+1)^(Fintype.card D ^ 2) := by
  classical
  have h := (orbit_linear lin fixed).fintype_card_le_finrank
  rw [Module.finrank_pi,Fintype.card_coe] at h
  simpa only [Fintype.card_prod,sq] using h.trans (type_card (D × D) n)

end PeakForms
#print axioms PeakForms.pairedEntry
#print axioms PeakForms.paired_extract
#print axioms PeakForms.orbit_linear
#print axioms PeakForms.orbit_bound
