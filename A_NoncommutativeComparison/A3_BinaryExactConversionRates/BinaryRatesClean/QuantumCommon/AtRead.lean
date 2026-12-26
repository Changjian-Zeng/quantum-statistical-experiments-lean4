import QuantumCommon.AtTest
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 2000000

variable {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq O} {X T : ℝ → ℝ → ℝ}

def atScore (a b c u v : ℝ) := -2*log c - u*log a - v*log b

def AtBand {D : Type} [Fintype D] (n : ℕ) (X : ℝ → ℝ → ℝ)
    (a : Fin 2 → D → ℝ) (c : D → ℝ) : Prop :=
  ∀ u v, u ∈ Set.Icc (0:ℝ) 1 → v ∈ Set.Icc (0:ℝ) 1 →
    (∀ g, n*X u v ≤ atScore (a 0 g) (a 1 g) (c g) u v) ∧
    ∃ g, atScore (a 0 g) (a 1 g) (c g) u v ≤ n*X u v + 2*log (Fintype.card D)

def AtRead (Z : Fin 2 → Sq I) (X : ℝ → ℝ → ℝ) : Prop :=
  ∀ n : ℕ, 0 < n →
  ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D) (s : Fin 2 → Sq (Fin n → I))
    (P : Fin 2 → D → Sq (Fin n → I)) (E : D → Sq (Fin n → I)) (v : Fin 2 → D → ℝ)
    (c : D → ℝ), AtAngleTags (fcBlock Z n) s P E v c ∧
    Fintype.card D ≤ ((n+1)^(Fintype.card I ^ 2))^3 ∧
    AtBand n X (fun i g => (E g).trace.re*v i g) c

theorem atMesh_mem {L : ℕ} (hl : 0 < L) {u : ℝ} (hu : AtMesh L u) :
    u ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨j,hj,rfl⟩ := hu
  exact ⟨by positivity, (div_le_one (by positivity : (0:ℝ) < L)).mpr (by exact_mod_cast hj)⟩

theorem atScore_scale (a b c u v m : ℝ) :
    atScore a b c u v / m = 2*atScale m c+u*atScale m a+v*atScale m b := by
  unfold atScore atScale
  ring

theorem atBand_test {D J : Type} [Fintype D] [Fintype J]
    {a : Fin 2 → D → ℝ} {c : D → ℝ} {b : Fin 2 → J → ℝ} {d : J → ℝ}
    {α β p L : ℕ} (hp : 0 < p) (hl : 0 < L)
    (hx : AtBand (p*L^2*α) X a c) (hy : AtBand (p*β) T b d)
    (h : ∀ u v, AtMesh L u → AtMesh L v → β * T u v ≤ α * X u v) :
    AtTest ((p:ℝ)*↑(L^2:ℕ)) p L (2*log (Fintype.card J)/p) a c b d := by
  intro g u v hu hv
  have hu' := atMesh_mem hl hu
  have hv' := atMesh_mem hl hv
  have h₀ := (hx u v hu' hv').1 g
  obtain ⟨j,h₁⟩ := (hy u v hu' hv').2
  have hm : (0:ℝ) < p*↑(L^2:ℕ) := by positivity
  have hp' : (0:ℝ) < p := by positivity
  have h₂ : (α:ℝ)*X u v ≤ atScore (a 0 g) (a 1 g) (c g) u v / (p*↑(L^2:ℕ)) := by
    rw [le_div_iff₀ hm]
    push_cast at h₀ ⊢
    linarith only [h₀]
  have h₃ : atScore (b 0 j) (b 1 j) (d j) u v / p ≤ β*T u v+2*log (Fintype.card J)/p := by
    rw [div_le_iff₀ hp',add_mul,div_mul_cancel₀ _ hp'.ne']
    push_cast at h₁
    linarith only [h₁]
  rw [atScore_scale] at h₂ h₃
  refine ⟨j,?_⟩
  linarith only [h₂,h₃,h u v hu hv]

end QuantumCommon
