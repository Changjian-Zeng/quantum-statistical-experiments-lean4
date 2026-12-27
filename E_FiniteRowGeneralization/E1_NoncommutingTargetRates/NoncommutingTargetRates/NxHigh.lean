import NxHighLegal
import NxHighTest
import NxHighBalance

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing ChebyshevSelector
  SupportCompletion CentralTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m n s g l : ℕ} {D T I J : Type} [Fintype D] [DecidableEq D]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {P : Sq D} {V : T → Sq D} {μ η : ℝ}
variable {S : Finset (Fin m)}
local notation "Y" => Fin n → D
local notation "Z" => Fin s → D
local notation "W" => Fin m → D

theorem high_shuffle (G : CPMap I I) (e : J ≃ I) :
    ∃ F : CPMap J J, F.krausSum = G.krausSum.submatrix e e ∧
      ∀ k, ∃ j, F.kraus k = (G.kraus j).submatrix e e := by
  refine ⟨⟨G.krausLen,fun k => (G.kraus k).submatrix e e⟩,?_,fun k => ⟨k,rfl⟩⟩
  change ∑ k, ((G.kraus k).submatrix e e)ᴴ * (G.kraus k).submatrix e e =
    (∑ k, (G.kraus k)ᴴ * G.kraus k).submatrix e e
  simp only [conjTranspose_submatrix,submatrix_mul_equiv]
  ext x y
  simp only [Matrix.sum_apply,submatrix_apply]

variable [Nonempty D] [Fintype T] [DecidableEq T] [Nonempty T]

def HighBranch (P : Sq D) (V : T → Sq D) (S : Finset (Fin m)) (l g : ℕ) (E : Sq W) : Prop :=
  ∃ F : CPMap W W, F.krausSum = E ∧
    (∀ k, F.kraus k ∈ degreeSpace D m (S.card+3*g)) ∧
    ∀ k i, Tens m (V i) * F.kraus k * OccupQ P S * RareProj (V i) m l =
      F.kraus k * OccupQ P S * RareProj (V i) m l

theorem high_branch (w : HighPair P V) (hu : μ ≤ 1)
    (hμ : μ • (1:Sq D) ≤ ExclusionMean (fun i => V i-P))
    (S : Finset (Fin m)) (hs : S.card = s)
    (hl : (Fintype.card T:ℝ)*l ≤ μ*s/2)
    (h : HighChild V (m-s) l g)
    (x : D → ℂ) (hx : star x ⬝ᵥ x = 1) (hv : ∀ i, V i *ᵥ x = x)
    (E : Sq W) (hE : SlotsOn S E) (ha : Eᴴ = E) (hd : ‖E-1‖ ≤ η)
    (hc : AlphaSmall (Fintype.card D) (Fintype.card T) (m-s) s g 1 μ η) :
    HighBranch P V S l g E := by
  obtain ⟨u⟩ := high_split S hs rfl
  obtain ⟨H,hH,hH',hH''⟩ := u.test hE ha hd
  obtain ⟨F,hf,hg,hh⟩ := high_balance w hu hμ hl h x hx hv H hH'' hH' hc
  obtain ⟨G,hG,hk⟩ := high_fill_cp _ (high_pow_gram s hx) F
  obtain ⟨B,hB,hb⟩ := high_shuffle G (u.word D)
  refine ⟨B,by rw [hB,hG,hf,hH],?_,?_⟩
  · intro k
    obtain ⟨a,ha'⟩ := hb k
    obtain ⟨j,hj⟩ := hk a
    rw [ha',hj]
    exact u.fill_degree (g := 3*g) (HighPow s x) (F.kraus j) (hg j)
  intro k i
  obtain ⟨a,ha'⟩ := hb k
  obtain ⟨j,hj⟩ := hk a
  rw [ha',hj]
  exact u.merge (l := l) w (F.kraus j) x i (hv i) (hh j i)

theorem high_plain (w : HighPair P V) (hu : μ ≤ 1)
    (hμ : μ • (1:Sq D) ≤ ExclusionMean (fun i => V i-P))
    (S : Finset (Fin m)) (hs : S.card = s)
    (hl : (Fintype.card T:ℝ)*l ≤ μ*s/2)
    (h : HighChild V (m-s) l g)
    (x : D → ℂ) (hx : star x ⬝ᵥ x = 1) (hv : ∀ i, V i *ᵥ x = x)
    (hc : AlphaSmall (Fintype.card D) (Fintype.card T) (m-s) s g 1 μ 0) :
    HighBranch P V S l g 1 := by
  apply high_branch w hu hμ S hs hl h x hx hv 1 _ conjTranspose_one (by simp) hc
  exact (degree_slots _ _).mpr ⟨1,(slotEmbed_one S).symm⟩

end NoncommutingTargetRates
