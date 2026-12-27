import AlgebraRead
import SplitFrame
import SmallMap

/-! Reversible compression and a common spectral decomposition for all labels. -/
noncomputable section
namespace ArcFamily
open Matrix QCert QuantumCommon BlockDiagMemory RegularBridge WordFixed WindowBridge ArcOrder
open JointGrid
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 2100000

variable {I O L : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

omit [DecidableEq I] in
theorem definite_rep {x : O → Sq I} {T : Sq I} (hx : BasisOrtho x)
    (ht : T.PosDef) (hs : ∀ j, T * x j ∈ Submodule.span ℂ (Set.range x)) :
    (leftRep x T).PosDef := by
  apply (leftRep_positive hx ht.posSemidef hs).posDef_iff_mulVec_injective.mpr
  intro v w e
  have hv (l : I) : basisK x l *ᵥ v = basisK x l *ᵥ w := by
    apply ht.mulVec_injective
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← basis_intertwine hx hs,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e]
  have h : (∑ l, (basisK x l)ᴴ * basisK x l) *ᵥ v =
      (∑ l, (basisK x l)ᴴ * basisK x l) *ᵥ w := by
    simp only [Matrix.sum_mulVec, ← Matrix.mulVec_mulVec, hv]
  rwa [basis_gram hx, Matrix.one_mulVec, Matrix.one_mulVec] at h

theorem compressed_definite {A : Sq I} (ha : A.PosDef) (n : ℕ) :
    (WordFixed.compressed (fun _ => A) n 0).PosDef := by
  let B := center_scale (wordBasis I n)
  have hb : IsUnit B := isUnit_of_mul_isUnit_right (x := B * center_mass (wordBasis I n))
    (by rw [show B * center_mass (wordBasis I n) * B = 1 from center_scale_norm (word_one I n)]
        exact isUnit_one)
  have h := tensorPowerMat_posDef ha n
  have p := h.posSemidef.mul_mul_conjTranspose_same B
  rw [show Bᴴ = B from center_scale_herm _] at p
  exact definite_rep (word_ortho I n) (p.posDef_iff_isUnit.mpr ((hb.mul h.isUnit).mul hb))
    (word_scaled (arcOrbit_tensor A n))

def compress (X : Packet L) (n : ℕ) : Packet L where
  D := PairClass X.D n
  val l := WordFixed.compressed (fun _ => X.val l) n 0
  hp l := compressed_definite (X.hp l) n

theorem compress_nonempty (X : Packet L) [Nonempty X.D] (n : ℕ) :
    Nonempty (compress X n).D := by
  obtain ⟨x⟩ := ‹Nonempty X.D›
  exact ⟨classOf (I := X.D) (n := n) (fun _ => x, fun _ => x)⟩

theorem basis_channels {x : O → Sq I} {B : Sq I} {Z : L → Sq I} {Y : L → Sq O}
    (hx : BasisOrtho x) (hb : Bᴴ = B) (hn : B * center_mass x * B = 1)
    (hc : ∀ i, B * Z i = Z i * B)
    (he : ∀ i l, basisK x l * Y i = (B * Z i * B) * basisK x l) :
    Exact Z Y ∧ Exact Y Z := by
  have hr := basis_gram hx
  have hn' : B * (∑ l, basisK x l * (basisK x l)ᴴ) * B = 1 := by
    rw [basis_sum]
    exact hn
  refine ⟨⟨kraus_channel (fun l => (basisK x l)ᴴ * B)
    (compress_normal (show B.IsHermitian from hb) hn'), fun i => ?_⟩,
    ⟨kraus_channel (basisK x) hr, fun i => ?_⟩⟩
  · rw [kraus_channel_apply]
    calc
      _ = ∑ l, ((basisK x l)ᴴ * basisK x l) * Y i := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [conjTranspose_mul, conjTranspose_conjTranspose, hb,
          Matrix.mul_assoc (basisK x l)ᴴ (basisK x l), he]
        simp only [Matrix.mul_assoc]
      _ = Y i := by rw [← Matrix.sum_mul, hr, Matrix.one_mul]
  · rw [kraus_channel_apply]
    simpa only [he, Matrix.mul_assoc, ← Matrix.mul_sum] using compress_recover hn' (hc i)

theorem compress_exact (X : Packet L) (n : ℕ) :
    Exact (X.tensor n).val (compress X n).val ∧ Exact (compress X n).val (X.tensor n).val :=
  basis_channels (word_ortho X.D n) (center_scale_herm _) (center_scale_norm (word_one X.D n))
    (fun l => (word_scale_comm (arcOrbit_tensor (X.val l) n)).symm)
    (fun l => basis_intertwine (word_ortho X.D n)
      (word_scaled (arcOrbit_tensor (X.val l) n)))

theorem compress_frame (X : Packet L) (n : ℕ) :
    ∃ (D : Type) (_ : Fintype D) (m : D → ℝ)
      (R : D → Matrix (X.tensor n).D (compress X n).D ℂ),
      (∀ j, 0 < m j) ∧ (∑ j, (R j)ᴴ * R j = 1) ∧
      (∑ j, (m j)⁻¹ • (R j * (R j)ᴴ) = 1) ∧
      ∀ j l, (X.tensor n).val l * R j = (m j : ℂ) • (R j * (compress X n).val l) := by
  have hp := center_pos (word_one X.D n)
  obtain ⟨J, _, m, S, s⟩ := atAngle_spectrum hp.posSemidef
  have a := mass_complete hp s
  exact ⟨J × (Fin n → X.D), inferInstance, fun p => m p.1,
    splitCol S (basisK (wordBasis X.D n)), fun p => s.pos p.1,
    splitCol_norm s a (basis_gram (word_ortho X.D n)), split_reverse s a, fun p l =>
      splitCol_intertwine s (mass_commute hp s (word_comm (arcOrbit_tensor (X.val l) n)))
        (word_intertwine (fun _ => X.val l) n 0) p⟩

theorem compress_map {X Y : Packet L} (h : Exact X.val Y.val) (n : ℕ) :
    ∃ (E : Type) (_ : Fintype E) (K : E → Matrix (compress Y n).D (compress X n).D ℂ),
      Fintype.card E ≤ (n + 1) ^ (Fintype.card X.D ^ 2 + Fintype.card Y.D ^ 2) ∧
      (∑ e, (K e)ᴴ * K e = 1) ∧
      ∀ i, ∑ e, K e * (compress X n).val i * (K e)ᴴ = (compress Y n).val i := by
  obtain ⟨Ψ, hΨ⟩ := exact_trans (compress_exact X n).2
    (exact_trans (exact_power h n) (compress_exact Y n).1)
  obtain ⟨Φ, len, eq⟩ := (winKrausCount_least Ψ).1
  refine ⟨Fin Φ.krausLen, inferInstance, Φ.kraus, ?_, Φ.trace_preserving,
    fun i => (eq _).trans (hΨ i)⟩
  rw [Fintype.card_fin, len, pow_add]
  apply ((winKrausCount_le Ψ).trans (min_le_left _ _)).trans
  rw [Fintype.card_prod]
  exact Nat.mul_le_mul (card_pairClass X.D n) (card_pairClass Y.D n)

end ArcFamily
