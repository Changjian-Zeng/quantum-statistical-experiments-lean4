import OrbitSandwich
import OrbitPath
import OrbitSharp
import JointConclusion

noncomputable section
namespace LieMemory
open Matrix NormedSpace BlockDiagMemory QuantumCommon
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {h d : ℕ} {X : Fin h → Space d} {a : Fin h}

/-- Logarithmic spectral gaps and the normalized tangent in the same frame. -/
def PathSpectrum (P Q : Space d) (t : ℝ) : Prop :=
  ∃ (s : Fin d → ℝ) (U : Space d), Uᴴ * U = 1 ∧
    Uᴴ * anchor (pulseRow P Q t) * U = edgeAxis s ∧
    (∀ e : Edge d, edgeGap s e ≠ 0) ∧
    Function.Injective (fun e : Edge d => (edgeGap s e)^2) ∧
    ∀ e : Edge d, (Uᴴ * pathDirection P Q t * U) e.val.1 e.val.2 ≠ 0

theorem spectrum_degree {j : Fin h} (ha : (X a).PosDef) (hj : (X j).PosDef) {t : ℝ}
    (atPoint : PathSpectrum (X a) (X j) t) : exponent X a = d*(d-1)/2 := by
  obtain ⟨s,U,hu,diag,hne,hinj,hall⟩ := atPoint
  obtain ⟨W,hw,ha',hd⟩ := path_frame ha hj t
  have lift (M : Space d) : (W*U)ᴴ * (W*M*Wᴴ) * (W*U) = Uᴴ * M * U := by
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᴴ W U,hw,Matrix.one_mul,← Matrix.mul_assoc Wᴴ W,hw,Matrix.one_mul]
  let V := hull (generators X a)
  have hz : anchor (X a) ∈ V := hull_includes _ (Set.mem_insert _ _)
  have hy : direction (X a) (X j) ∈ V :=
    hull_includes _ (Set.mem_insert_of_mem _ ⟨j,rfl⟩)
  have st := sandwich_stable (generated_hermitian X a) (hull_closed _) ha hz
    (V.smul_mem (t/2) hy)
  refine le_antisymm (exponent_ceiling X a) (Nat.div_le_div_right ?_)
  refine frame_peak s (W*U) ?_ (generated_hermitian X a) (hull_closed _) st hy ?_ hne hinj ?_
  · rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Wᴴ W,hw,Matrix.one_mul,hu]
  · rw [← ha',lift,diag]
  · rw [← hd,lift]
    exact hall

def PeakDelivery (X : Fin h → Space d) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n m : ℕ, m ≤ n →
    RankExact ((m+1)^(d*(d-1)/2)) (copies X n) (copies X m) ∧
    ∀ aux : Bool, c * (max 1 ((m:ℝ) / (((n-m:ℕ):ℝ)+1)^3))^(d*(d-1)/2)
      ≤ (cost aux X n m : ℝ) ∧ cost aux X n m ≤ (m+1)^(d*(d-1)/2)

theorem peak_delivery (hx : ∀ i, IsFaithfulState (X i))
    (eq : exponent X a = d*(d-1)/2) : PeakDelivery X := by
  obtain ⟨c,pos,low⟩ := memory_lower hx a
  rw [eq] at low
  refine ⟨c,pos,fun n m le => ⟨sharp_delivery (fun i => (hx i).isQuantumState) le,
    fun aux => ⟨low _ _ _ le ?_,sharp_upper hx aux le⟩⟩⟩
  obtain ⟨hk,H⟩ := optimal aux hx le
  exact ⟨hk,H.imp id (fun f => ⟨rfl,f.2⟩)⟩

theorem path_extremum (hx : ∀ i, IsFaithfulState (X i)) {j : Fin h} {t : ℝ}
    (atPoint : PathSpectrum (X a) (X j) t) :
    exponent X a = d*(d-1)/2 ∧ PeakDelivery X := by
  have eq := spectrum_degree (hx a).1 (hx j).1 atPoint
  exact ⟨eq,peak_delivery hx eq⟩

theorem two_state_extremum (d : ℕ) [NeZero d] :
    ∃ P : Fin 2 → Space d, (∀ i, IsFaithfulState (P i)) ∧
      (∀ i, exponent P i = d*(d-1)/2) ∧ PeakDelivery P ∧
      ∀ (D : ℕ) (aux : Bool), ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n m : ℕ, m ≤ n → n-m ≤ D →
        c * ((n:ℝ)+1)^(d*(d-1)/2) ≤ (cost aux P n m : ℝ) ∧
        (cost aux P n m : ℝ) ≤ C * ((n:ℝ)+1)^(d*(d-1)/2) := by
  obtain ⟨P,hp,eq⟩ := maximal_pair d
  refine ⟨P,hp,fun i => ?_,peak_delivery hp eq,fun D aux => ?_⟩
  · exact (uniform_degree_unique (faithful_memory hp i false) (faithful_memory hp 0 false)).trans eq
  · rw [← eq]
    exact bounded_loss (faithful_memory hp 0 aux) D

theorem minimum_rows (hd : 2 ≤ d) :
    IsLeast {u : ℕ | ∃ (P : Fin u → Space d) (i : Fin u),
      (∀ j, IsFaithfulState (P j)) ∧ exponent P i = d*(d-1)/2} 2 := by
  let _ : NeZero d := ⟨by omega⟩
  obtain ⟨P,hp,eq⟩ := maximal_pair d
  refine ⟨⟨P,0,hp,eq⟩,?_⟩
  rintro u ⟨Q,i,_,e⟩
  have mul := Nat.mul_le_mul hd (show 1 ≤ d-1 by omega)
  by_contra! lt
  have hu : u = 1 := by have := i.isLt; omega
  subst u
  rw [singleton_exponent] at e
  omega

theorem one_state_delivery {P : Fin 1 → Space d} (hp : ∀ i, IsFaithfulState (P i))
    (aux : Bool) {n m : ℕ} (le : m ≤ n) : cost aux P n m = 1 :=
  zero_cost_one hp 0 (singleton_exponent P 0) aux le

end LieMemory