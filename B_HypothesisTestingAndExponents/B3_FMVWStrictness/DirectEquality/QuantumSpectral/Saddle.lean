import QuantumSpectral.SaddleCore
import QuantumSpectral.EffectDomain

/-! A least favorable pair and a single optimal binary test. -/
namespace QuantumSpectral
open Set

variable {m : ℕ}

theorem risk_saddle (U V : Set (Mat (Fin m)))
    (nu : U.Nonempty) (cu : Convex ℝ U) (ku : IsCompact U)
    (nv : V.Nonempty) (cv : Convex ℝ V) (kv : IsCompact V) :
    ∃ T : Mat (Fin m), Eff T ∧ ∃ p ∈ U ×ˢ V,
      (∀ q ∈ U ×ˢ V, risk q.1 q.2 T ≤ risk p.1 p.2 T) ∧
      (∀ S, Eff S → risk p.1 p.2 T ≤ risk p.1 p.2 S) :=
  risk_saddle_on {T : Mat (Fin m) | Eff T} (U ×ˢ V)
    (effect_nonempty m) (effect_convex m) (effect_compact m)
    (nu.prod nv) (cu.prod cv) (ku.prod kv)

theorem risk_uniform (U V : Set (Mat (Fin m)))
    (nu : U.Nonempty) (cu : Convex ℝ U) (ku : IsCompact U)
    (nv : V.Nonempty) (cv : Convex ℝ V) (kv : IsCompact V)
    (c : ℝ) (each : ∀ A ∈ U, ∀ B ∈ V, ∃ T, Eff T ∧ risk A B T ≤ c) :
    ∃ T : Mat (Fin m), Eff T ∧ ∀ A ∈ U, ∀ B ∈ V, risk A B T ≤ c := by
  obtain ⟨T,ht,p,hp,worst,best⟩ := risk_saddle U V nu cu ku nv cv kv
  obtain ⟨S,hs,bound⟩ := each p.1 hp.1 p.2 hp.2
  exact ⟨T,ht,fun A ha B hb => (worst (A,B) ⟨ha,hb⟩).trans ((best S hs).trans bound)⟩

end QuantumSpectral
