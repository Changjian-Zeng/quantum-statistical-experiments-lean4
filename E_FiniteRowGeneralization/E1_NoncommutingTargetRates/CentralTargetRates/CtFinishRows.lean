import CtBlocks

namespace CentralTargetRates
open Matrix QuantumCommon QCert BlockDiagMemory Filter Topology CatalystCenterPetz
open scoped ENNReal
variable {T I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : T → Sq I} {Y : T → Sq J}

theorem rate_restrict {U : Type} (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (f : U → T) :
    asymptoticRateOf (plainBlocks X Y) ≤ asymptoticRateOf (plainBlocks (X ∘ f) (Y ∘ f)) := by
  rw [rate_eq_blocks (plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)),
    rate_eq_blocks (plain_stable (X ∘ f) (Y ∘ f)
      (fun i => (hx (f i)).2) (fun i => (hy (f i)).2))]
  apply sSup_le_sSup
  rintro _ ⟨v,⟨n,m,hn,⟨Φ,hΦ⟩,he⟩,hv⟩
  exact ⟨v,⟨n,m,hn,⟨Φ,fun i => hΦ (f i)⟩,he⟩,hv⟩

theorem free_restrict {U : Type} (hx : ∀ i, IsQuantumState (X i)) (Y : T → Sq J)
    (f : U → T) : freeRate X Y ≤ freeRate (X ∘ f) (Y ∘ f) := by
  apply iInf_mono
  intro ε
  apply iSup_le
  intro Z
  exact le_iSup_of_le ⟨Z.val ∘ f,⟨fun i => Z.2.1.1 (f i),trivial⟩,fun i => Z.2.2 (f i)⟩
    (rate_restrict hx Z.2.1.1 f)

theorem central_rate_eq_free [Nonempty J] [Fintype T] [Nonempty T]
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i)) (hc : Central Y) :
    asymptoticRateOf (plainBlocks X Y) = freeRate X Y := by
  classical
  refine le_antisymm (ordinary_le_free X hy) ?_
  by_cases hf : 0 < freeRate X Y
  case neg => exact (le_of_not_gt hf).trans bot_le
  let U : Type := ↥(Set.range X)
  let f : U → T := fun u => Classical.choose u.property
  have hrep (u : U) : X (f u) = u.val := Classical.choose_spec u.property
  let g : T → U := Set.rangeFactorization X
  let _ : Nonempty U := (Set.range_nonempty X).to_subtype
  let _ : Fintype U := Fintype.ofFinite U
  have hi : Function.Injective (X ∘ f) := by
    intro u v he
    exact Subtype.ext ((hrep u).symm.trans (he.trans (hrep v)))
  have hx' : ∀ i, IsQuantumState ((X ∘ f) i) := fun i => hx (f i)
  have hy' : ∀ i, IsQuantumState ((Y ∘ f) i) := fun i => hy (f i)
  have hr := rate_of_blocks hx' hy'
    (fun _ _ _ => central_blocks hx' hy' hi (fun i j => hc (f i) (f j)))
  refine (free_restrict hx Y f).trans (hr.ge.trans ?_)
  have eqX : (X ∘ f) ∘ g = X := funext fun i => hrep (g i)
  have eqY : (Y ∘ f) ∘ g = Y := funext fun i =>
    DirectionalCalibration.positive_equal hx hf (f (g i)) i (hrep (g i))
  have hr' := rate_restrict hx' hy' g
  rwa [eqX,eqY] at hr'

end CentralTargetRates
