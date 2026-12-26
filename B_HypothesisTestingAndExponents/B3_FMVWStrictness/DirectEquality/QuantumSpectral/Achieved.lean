import QuantumSpectral.Priors
import QuantumSpectral.WorstRisk
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

variable {U V : Set (Mat (Fin m))}

theorem allows_hull (c : ℝ) : Allows U V c ↔ Allows (convexHull ℝ U) (convexHull ℝ V) c := by
  simp only [Allows, hull_risk_iff U V]

theorem attained (nu : U.Nonempty) (ku : IsCompact U) (nv : V.Nonempty) (kv : IsCompact V) :
    ∃ T : Mat (Fin m), Eff T ∧ ∃ p ∈ convexHull ℝ U ×ˢ convexHull ℝ V,
      (∀ A ∈ U, ∀ B ∈ V, risk A B T ≤ loss U V) ∧
      risk p.1 p.2 T = loss U V ∧ (∀ S, Eff S → loss U V ≤ risk p.1 p.2 S) := by
  obtain ⟨T,hT,p,hp,worst,best⟩ := prior_saddle U V nu ku nv kv
  have least : IsLeast {c | Allows U V c} (risk p.1 p.2 T) := by
    refine ⟨⟨T,hT,worst⟩,?_⟩
    rintro c ⟨S,hS,ok⟩
    exact (best S hS).trans ((hull_risk_iff U V S c).mp ok _ hp.1 _ hp.2)
  rw [loss,least.csInf_eq]
  exact ⟨T,hT,p,hp,worst,rfl,best⟩

theorem allows_loss (nu : U.Nonempty) (ku : IsCompact U) (nv : V.Nonempty) (kv : IsCompact V) :
    Allows U V (loss U V) := by
  obtain ⟨T,ht,_,_,hw,_⟩ := attained nu ku nv kv
  exact ⟨T,ht,hw⟩

end QuantumSpectral
