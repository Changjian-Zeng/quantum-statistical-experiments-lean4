import NcDimTape
import NcRep
import NcAction
import DcInitial
import RowLists
import QuantumCommon.Choi

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration
open scoped Kronecker ComplexOrder MatrixOrder

variable {m n b c a r : ℕ} {I D K T : Type}
    [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype K] [DecidableEq K] [Fintype T] [DecidableEq T]
    {p : T → (Unit ⊕ T) → ℝ} {X : T → Sq I} {Y V : T → Sq D}
local notation "W" => Fin m → D
local notation "E" => Space m D Unit
local notation "U" => (1 : Sq Unit)

theorem return_attach (Φ : CPTPMap K D) :
    ∃ G : CPTPMap K (D × Unit), ∀ A, G.apply A = Φ.apply A ⊗ₖ U := by
  have ht : (TapeUnit Φ.toCPMap).krausSum = 1 := (tape_unit_gram _).trans Φ.trace_preserving
  refine ⟨⟨TapeUnit Φ.toCPMap,ht⟩,fun A => ?_⟩
  ext ⟨x,⟨⟩⟩ ⟨y,⟨⟩⟩
  rw [kroneckerMap_apply,Matrix.one_apply_eq,mul_one]
  exact tape_unit_apply Φ.toCPMap A x y

theorem return_side (K D : Type) [Fintype K] [DecidableEq K] [Fintype D] [DecidableEq D] :
    ∃ G : CPTPMap (D × K) (D × Unit),
      ∀ (A : Sq D) (Z : Sq K), Z.trace = 1 → G.apply (A ⊗ₖ Z) = A ⊗ₖ U := by
  obtain ⟨F,hF⟩ := constant_state_channel K U ⟨Matrix.PosSemidef.one,by simp⟩
  refine ⟨kronChannel (CPTPMap.id D) F,fun A Z hz => ?_⟩
  rw [kron_apply,CPTPMap.id_apply,hF,hz,one_smul]

theorem return_channel (F : CPTPMap (Space m D K) W) (G : T → CPTPMap E E) :
    ∃ Φ : CPTPMap (Space m D K × (Unit ⊕ T)) E,
      ∀ (A : Sq W) (Z : Sq K), Z.trace = 1 → ∀ p : T → (Unit ⊕ T) → ℝ, ∀ i,
      Φ.apply ((A ⊗ₖ Z) ⊗ₖ diagLaw (p i)) =
        (∑ j, (Rep p i j : ℂ) • (G j).apply (A ⊗ₖ U)) +
        (Fail p i : ℂ) • (F.apply (A ⊗ₖ Z) ⊗ₖ U) := by
  obtain ⟨J,hJ⟩ := return_attach F
  obtain ⟨H,hH⟩ := return_side K W
  let L : (Unit ⊕ T) → CPTPMap (Space m D K) E :=
    Sum.elim (fun _ => J) (fun j => (G j).comp H)
  obtain ⟨Φ,hΦ⟩ := RowLists.controlled L
  refine ⟨Φ,fun A Z hz p i => ?_⟩
  rw [hΦ,Fintype.sum_sum_type,Fintype.sum_unique,add_comm]
  simp only [diagLaw,diagonal_apply_eq,L,Sum.elim_inl,Sum.elim_inr,
    CPTPMap.comp_apply,hH A Z hz,hJ]
  rfl

theorem return_exact (Ω : T → Sq W) (Z : T → Sq K) (hz : ∀ i, (Z i).trace = 1)
    (F : CPTPMap (Space m D K) W) (G : T → CPTPMap E E) (R : T → Sq W)
    (he : ∀ i, (∑ j, (Rep p i j : ℂ) • (G j).apply (Ω i ⊗ₖ U)) +
      (Fail p i : ℂ) • (F.apply (Ω i ⊗ₖ Z i) ⊗ₖ U) = R i ⊗ₖ U) :
    Exact (fun i => (Ω i ⊗ₖ Z i) ⊗ₖ diagLaw (p i)) R := by
  obtain ⟨Φ,hΦ⟩ := return_channel F G
  exact exact_trans ⟨Φ,fun i => (hΦ _ _ (hz i) p i).trans (he i)⟩
    (exact_drop R (fun _ => U) (fun _ => by simp))

theorem return_super (Ω : T → Sq W) (Z : T → Sq K) (hz : ∀ i, (Z i).trace = 1)
    (F : CPTPMap (Space m D K) W) (G : T → Super m D Unit Unit)
    (hg : ∀ j, QCert.channel (ActionMap (G j))) (R : T → Sq W)
    (he : ∀ i, (∑ j, (Rep p i j : ℂ) • ActionMap (G j) (Ω i ⊗ₖ U)) +
      (Fail p i : ℂ) • (F.apply (Ω i ⊗ₖ Z i) ⊗ₖ U) = R i ⊗ₖ U) :
    Exact (fun i => (Ω i ⊗ₖ Z i) ⊗ₖ diagLaw (p i)) R := by
  choose L hL using fun j => (channel_iff_kraus _).mp (hg j)
  refine return_exact Ω Z hz F L R (fun i => ?_)
  simp only [hL]
  exact he i

end NoncommutingTargetRates
