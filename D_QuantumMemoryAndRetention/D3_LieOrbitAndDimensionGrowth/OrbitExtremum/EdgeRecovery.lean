import DiskBoundary
import StripCone
import HeightLaw

noncomputable section
namespace LieMemory
open MeasureTheory Metric AddCircle Filter Topology Matrix
open scoped Matrix.Norms.L2Operator
variable {d : ℕ} {a b : ℝ} {G H : BoundaryCircle → Space d} {P : ℝ → Space d}

def stripCone (w : ℂ) (C : ℝ) : Set ℂ :=
  {z | |z.re| < 1 ∧ ‖z - w‖ ≤ C * (1 - |z.re|)}

def StripLimit (F : ℂ → Space d) (w : ℂ) (X : Space d) : Prop :=
  ∀ C : ℝ, 0 ≤ C → Tendsto F (𝓝[stripCone w C] w) (𝓝 X)

theorem strip_limit_of_disk {w : ℂ} {X : Space d} (hw : |w.re| = 1)
    (h : ∀ K : ℝ, 0 ≤ K → Tendsto (diskMatrix G)
      (𝓝[diskCone (stripCoordinate w) K] (stripCoordinate w)) (𝓝 X)) :
    StripLimit (stripMatrix G) w X := by
  intro C hc
  obtain ⟨K,hk,r,hr,he⟩ := strip_cone hw hc
  apply (h K hk).comp (g := diskMatrix G) (f := stripCoordinate)
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨(stripCoordinate_edge_continuous hw).continuousWithinAt, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds w hr)] with z hz hd
  exact ⟨stripCoordinate_norm hz.1, he z hz.1 (by rwa [← dist_eq_norm]) hz.2⟩

def EdgeValues (F J : ℂ → Space d) (w : ℂ) (X : Space d) : Prop :=
  ∃ A B : Space d, StripLimit F w A ∧ StripLimit J w B ∧
    A * B = 1 ∧ B * A = 1 ∧ A * Aᴴ = X

theorem StripPair.edge_values (h : StripPair (circleData P) G H a b) :
    ∀ᵐ u : ℝ ∂volume,
      EdgeValues (stripMatrix G) (stripMatrix H) (1 + Complex.I * u) (P u) ∧
      EdgeValues (stripMatrix G) (stripMatrix H) (-1 + Complex.I * u) (P u)⁻¹ := by
  have hg : CircleAnalytic G :=
    ⟨fun i j => h.transposed.forward.1 j i, fun i j => h.transposed.forward.2 j i⟩
  have hh : CircleAnalytic H :=
    ⟨fun i j => h.transposed.backward.1 j i, fun i j => h.transposed.backward.2 j i⟩
  have both := ((disk_matrix_boundary hg).and (disk_matrix_boundary hh)).and h.boundary
  have e : ∀ᵐ t ∂circleLaw, ∀ w : ℂ, |w.re| = 1 → fourier 1 t = stripCoordinate w →
      EdgeValues (stripMatrix G) (stripMatrix H) w (edgeField P (stripCoordinate w)) := by
    filter_upwards [both] with t ht
    intro w hw he
    obtain ⟨⟨tg,th⟩,h₁,h₂,h₃⟩ := ht
    unfold circleData at h₃
    rw [he] at tg th h₃
    exact ⟨G t,H t,strip_limit_of_disk hw tg,strip_limit_of_disk hw th,h₁,h₂,h₃⟩
  filter_upwards [strip_right_ae e,strip_left_ae e] with u hu hv
  obtain ⟨t,et,ht⟩ := hu
  obtain ⟨s,es,hs⟩ := hv
  constructor
  · rw [← edge_right P u]
    exact ht _ (by simp) et
  · rw [← edge_left P u]
    exact hs _ (by simp) es

end LieMemory
