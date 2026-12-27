import NxSelectChannel
import NxRareSpace

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing ChebyshevSelector
  SupportCompletion CentralTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m K g d l : ℕ} {U : Type} [Fintype U] [DecidableEq U] {b r : ℝ}

variable {Q : Type} [Fintype Q] [DecidableEq Q]
local notation "D₀" => U ⊕ Q
local notation "P₀" => FloorP U Q
local notation "W" => Fin m → D₀
local notation "Sx" => Finset (Fin m)
local notation "Bx" => CountSelector (Fin m) m K g b r

local notation "Ms" => SlotSets m (K/3)
local notation "Js" => CountBlock (Fin m) K
local notation "Is" => (fun J : Js => CountIndex (countPairs J.val (K/3) g))
local notation "R" => Register m l Q

local notation "S₀" => Sparse m l U Q
local notation "Y₀" => BMat (Subtype.val : S₀ → W)
local notation "B₀" => SelectEncode Q m l

theorem select_sparse_fix :
    RareProj P₀ m l * Y₀ = Y₀ := by
  apply fix_mul _ (ortho_spec _).2.1
  rw [(ortho_spec _).2.2,rare_space_eq]

theorem select_encode_mul (u : U) :
    B₀ u * Y₀ = BMat (manyIn Q : Space m U R → Space m D₀ R) *
      BMat (sparseEncode u : S₀ → Space m U R) := by
  dsimp only
  rw [Matrix.mul_assoc,bmat_gram Subtype.val_injective,Matrix.mul_one,bmat_comp]

theorem select_sparse (u : U) (F : CPTPMap (Space m D₀ Unit) (Space m D₀ R))
    (hf : ∀ X, F.apply ((RareProj P₀ m l * X * (RareProj P₀ m l)ᴴ) ⊗ₖ (1:Sq Unit)) =
      B₀ u * X * (B₀ u)ᴴ) (X : Sq S₀) :
    F.apply ((Y₀ * X * (Y₀)ᴴ) ⊗ₖ (1:Sq Unit)) =
      ManyInset Q (BMat (sparseEncode u : S₀ → Space m U R) *
        X * (BMat (sparseEncode u : S₀ → Space m U R))ᴴ) := by
  have hi {A : Type} [Fintype A] (M : Matrix A W ℂ) :
      M * (Y₀ * X * (Y₀)ᴴ) * Mᴴ = M * Y₀ * X * (M * Y₀)ᴴ := by
    simp only [Matrix.mul_assoc,conjTranspose_mul]
  have he := hf (Y₀ * X * (Y₀)ᴴ)
  rw [hi,hi,select_sparse_fix,select_encode_mul] at he
  exact he.trans (by simp only [Matrix.mul_assoc,conjTranspose_mul])

theorem select_encode_channel (h : Bx) (u : U) (hlow : l < K/3)
    (A : Sx × Sx → Sq W)
    (hc : ∀ x ∈ countPairs univ (K/3) g, ∀ U : Sx, Commute (A x) (Occup P₀ U))
    (hf : ∀ x ∈ countPairs univ (K/3) g, A x * OccupQ P₀ x.2 = A x)
    (L : Ms → CPMap W W) (hl : ∀ S, (L S).krausSum * OccupQ P₀ S.val =
      SelectMain K g A S.val * OccupQ P₀ S.val)
    (T : ∀ J : Js, Is J → CPMap W W)
    (ht : ∀ J i, (T J i).krausSum * OccupQ P₀ J.val =
      SelectTest K g b r A J.val i * OccupQ P₀ J.val)
    (he : ∀ S : Ms, ∀ hs : S.val.card ≤ l,
      ∃ e : Fin (L S).krausLen ≃ (↥S.val → Q),
        ∀ j, (L S).kraus j * Occup P₀ S.val =
          (B₀ u).submatrix (fun x => (x,(⟨⟨S.val,hs⟩,e j⟩ : R))) id)
    {I : Type} (Z : I → Sq D₀) (hv : ∀ i, Commute P₀ (Z i))
    (hlz : ∀ i S j, Tens m (Z i) * (L S).kraus j * OccupQ P₀ S.val * RareProj (Z i) m l =
      (L S).kraus j * OccupQ P₀ S.val * RareProj (Z i) m l)
    (htz : ∀ i J t j, Tens m (Z i) * (T J t).kraus j * OccupQ P₀ J.val * RareProj (Z i) m l =
      (T J t).kraus j * OccupQ P₀ J.val * RareProj (Z i) m l)
    {q : ℕ} (hld : ∀ S j, (L S).kraus j ∈ degreeSpace D₀ m (K+g+3*q))
    (htd : ∀ J t j, (T J t).kraus j ∈ degreeSpace D₀ m (K+3*q)) :
    ∃ F : CPTPMap (Space m D₀ Unit) (Space m D₀ R),
      KrausDegree (K+2*(K+h.d)+2+g+3*q) F.toCPMap ∧
      (∀ i k, (Tens m (Z i) ⊗ₖ (1:Sq R)) * F.kraus k * (RareProj (Z i) m l ⊗ₖ (1:Sq Unit)) =
        F.kraus k * (RareProj (Z i) m l ⊗ₖ (1:Sq Unit))) ∧
      ∀ X : Sq S₀, F.apply ((Y₀ * X * (Y₀)ᴴ) ⊗ₖ (1:Sq Unit)) =
        ManyInset Q (BMat (sparseEncode u : S₀ → Space m U R) *
          X * (BMat (sparseEncode u : S₀ → Space m U R))ᴴ) := by
  let _ : Nonempty U := ⟨u⟩
  obtain ⟨F,hd,hz,hx⟩ := select_channel h (floor_p_idem U Q) (floor_p_adj U Q) hlow
    A hc hf L hl T ht (B₀ u) he Z hv hlz htz hld htd
  exact ⟨F,hd,hz,select_sparse u F hx⟩

end NoncommutingTargetRates
