import Frequencies
import TopWeight

noncomputable section
namespace LieMemory
open Matrix Module

variable {d h n : ℕ} {G : Submodule ℝ (Space d)} {B : Type} [AddCommGroup B] [Module ℂ B]

def complexBracket (cl : ClosedUnderAction G) (x y : complexForm G) : complexForm G :=
  ⟨commutator x.val y.val,bracket_closed cl x.property y.property⟩

def represents (cl : ClosedUnderAction G) (φ : complexForm G →ₗ[ℂ] End ℂ B) : Prop :=
  ∀ x y, φ (complexBracket cl x y) = φ x * φ y - φ y * φ x

def simpleAction (φ : complexForm G →ₗ[ℂ] End ℂ B) : Prop :=
  ∀ U : Submodule ℂ B, (∀ x, ∀ v ∈ U, φ x v ∈ U) → U = ⊥ ∨ U = ⊤

theorem generator_closure (cl : ClosedUnderAction G)
    (b : Basis (Fin n) ℂ (complexForm G)) (φ : complexForm G →ₗ[ℂ] End ℂ B)
    (rep : represents cl φ) : bracketSpan (fun i => φ (b i)) := by
  intro i j
  rw [← rep (b i) (b j)]
  let x := complexBracket cl (b i) (b j)
  change φ x ∈ _
  rw [← b.sum_repr x,map_sum]
  apply Submodule.sum_mem
  intro k _
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k,rfl⟩)

theorem generator_simpleAction (b : Basis (Fin n) ℂ (complexForm G))
    (φ : complexForm G →ₗ[ℂ] End ℂ B) (irr : simpleAction φ) :
    ∀ U : Submodule ℂ B, (∀ i, ∀ v ∈ U, φ (b i) v ∈ U) → U = ⊥ ∨ U = ⊤ := by
  intro U keep
  apply irr U
  intro x v hv
  rw [← b.sum_repr x,map_sum,LinearMap.sum_apply]
  apply U.sum_mem
  intro i _
  rw [map_smul,LinearMap.smul_apply]
  exact U.smul_mem _ (keep i v hv)

theorem generator_frequencies (cl : ClosedUnderAction G) (Z : complexForm G)
    (b : Basis (Fin n) ℂ (complexForm G)) (ω : Fin n → ℝ)
    (fr : ∀ i, Z.val * (b i : Space d) - (b i : Space d) * Z.val = (ω i : ℂ) • (b i : Space d))
    (φ : complexForm G →ₗ[ℂ] End ℂ B) (rep : represents cl φ) :
    frequency (φ Z) (fun i => φ (b i)) ω := by
  intro i
  have e : complexBracket cl Z (b i) = (ω i : ℂ) • b i := Subtype.ext (fr i)
  rw [← rep Z (b i),e,map_smul]

theorem generator_zero_commute (cl : ClosedUnderAction G)
    (φ : complexForm G →ₗ[ℂ] End ℂ B) (rep : represents cl φ)
    {x y : complexForm G} (com : Commute x.val y.val) : Commute (φ x) (φ y) := by
  have e : complexBracket cl x y = 0 := Subtype.ext (sub_eq_zero.mpr com.eq)
  exact sub_eq_zero.mp ((rep x y).symm.trans ((congrArg φ e).trans (map_zero φ)))

theorem representation_dimension (X : Fin h → Space d) (a : Fin h) :
    let G := hull (generators X a)
    ∃ Z : G, degree G Z = peak G ∧ ∀ W : ℝ, ∃ t : ℕ, 0 < t ∧
      ∀ (m : ℕ) (E : Type) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
        (φ : complexForm G →ₗ[ℂ] End ℂ E) (lo hi : ℝ),
        represents (hull_closed _) φ → simpleAction φ →
        spectralBounds (φ ⟨Z.val,real_part_mem Z.property⟩) lo hi →
        hi - lo ≤ m * W → (φ ⟨Z.val,real_part_mem Z.property⟩).HasEigenvalue (hi : ℂ) →
        finrank ℂ E ≤ t ^ exponent X a * (m+1) ^ exponent X a := by
  let G := hull (generators X a)
  have cl := hull_closed (generators X a)
  obtain ⟨Z,hz,hm,b,ω,mono,fr,comm,count⟩ := frequency_basis X a
  refine ⟨⟨Z,hz⟩,hm,?_⟩
  intro W
  obtain ⟨t,ht,bd⟩ := uniform_dimension ω mono W
  refine ⟨t,ht,?_⟩
  intro m E _ _ _ φ lo hi rep irr spec wd top
  let z : complexForm G := ⟨Z,real_part_mem hz⟩
  have h := bd m E (φ z) (fun i => φ (b i)) lo hi
    (generator_closure cl b φ rep) (generator_frequencies cl z b ω fr φ rep)
    spec wd top (fun i hi j hj => generator_zero_commute cl φ rep (comm i hi j hj))
    (generator_simpleAction b φ irr)
  rwa [count] at h

end LieMemory
