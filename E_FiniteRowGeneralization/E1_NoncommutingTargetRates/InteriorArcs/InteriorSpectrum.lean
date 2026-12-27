import InteriorOrder
import InteriorArcRate
import NormalizedPairs

noncomputable section
namespace PacketSystems
open Matrix QCert BlockDiagMemory JointGrid QuantumCommon CongruentForms
open OrderFamily Filter Real
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1100000
open CatalystCenterPetz
open scoped ENNReal
variable {T I J : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype J] [DecidableEq J] [Nonempty J] {X : T → Sq I} {Y : T → Sq J}
    {τ : Sq I} {σ : Sq J}

variable [Fintype T] [DecidableEq T] [Nonempty T]
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hτ : IsFaithfulState τ) (hσ : IsFaithfulState σ)

def middle : Set.Ioo (0:ℝ) 1 := ⟨1/2,by constructor <;> norm_num⟩

def sourcePath (t : Set.Ioo (0:ℝ) 1) : CompatibleTargets (inside hx hτ middle) :=
  ⟨inside hx hτ t,(inside_respects hx hx hτ hτ middle t).mpr (fun _ _ e => e)⟩

def targetPath (e : ∀ i j, X i = X j → Y i = Y j) (t : Set.Ioo (0:ℝ) 1) :
    CompatibleTargets (inside hx hτ middle) :=
  ⟨inside hy hσ t,(inside_respects hx hy hτ hσ middle t).mpr e⟩

def spectralValue {A : States T} (Z : CompatibleTargets A) (g : spectrum A) :=
  ENNReal.ofReal (g.val Z)

omit [Nonempty T] in
theorem spectral_continuous {A : States T} (Z : CompatibleTargets A) :
    Continuous (spectralValue Z) :=
  ENNReal.continuous_ofReal.comp ((continuous_apply Z).comp continuous_subtype_val)

theorem source_mono :
    Monotone (fun t => spectralValue (sourcePath hx hτ t)) := by
  intro s t h g
  have e : Respects (inside hx hτ t) (inside hx hτ s) :=
    (inside_respects hx hx hτ hτ t s).mpr (fun _ _ v => v)
  have k : 1 ≤ rate (inside hx hτ t) (inside hx hτ s) := by
    rw [← ENNReal.ofReal_one,stable_cutoff e]
    intro f hf
    rw [one_mul]
    exact hf.mono _ _ (mixed_order hx hτ s t h)
  have v := (spectrum_pair (sourcePath hx hτ t)
    (sourcePath hx hτ s) 1).mp k g.val g.property
  rw [one_mul] at v
  exact v

theorem spectral_interior (e : ∀ i j, X i = X j → Y i = Y j) (a : ℝ≥0∞) :
    a ≤ freeRate X Y ↔ ∀ g : spectrum (inside hx hτ middle),
      a * (⨆ t, spectralValue (targetPath hx hy hτ hσ e t) g) ≤
        ⨆ t, spectralValue (sourcePath hx hτ t) g := by
  let _ := isCompact_iff_compactSpace.mp (spectrum_compact (inside hx hτ middle))
  refine compact_neighborhood_rate hx hy hτ hσ
    (fun t => spectralValue (sourcePath hx hτ t))
    (fun t => spectralValue (targetPath hx hy hτ hσ e t))
    (fun _ => spectral_continuous _) (fun _ => spectral_continuous _)
    ?_ ?_ (fun _ _ => ENNReal.ofReal_ne_top) ?_ a
  · intro s t
    exact ⟨max s t,source_mono hx hτ (le_max_left s t),source_mono hx hτ (le_max_right s t)⟩
  · intro g
    refine ⟨middle,ENNReal.ofReal_pos.mpr ?_⟩
    exact zero_lt_one.trans_eq (spectrum_one g.val g.property).symm
  · intro t b u
    have p := spectrum_pair (sourcePath hx hτ t) (targetPath hx hy hτ hσ e b) u
    exact p.trans ⟨fun h g => h g.val g.property,fun h g hg => h ⟨g,hg⟩⟩

end PacketSystems
