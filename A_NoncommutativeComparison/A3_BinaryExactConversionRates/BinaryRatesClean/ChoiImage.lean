import AnchorCost

noncomputable section
namespace ArcOrder
open Matrix QuantumCommon QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

def weightedImage (Z : Fin 2 → Sq I) (B : Fin 2 → Sq O) (p : Fin 2 → ℝ) :
    Set (Fin 2 → Sq O) :=
  (fun C : Sq (I × O) => fun i => ((p i : ℂ) • linearOfChoi C (Z i)) - B i) ''
    fcChannels I O

variable (Z : Fin 2 → Sq I) (B : Fin 2 → Sq O) (p : Fin 2 → ℝ)

theorem image_compact : IsCompact (weightedImage Z B p) := by
  have h : IsCompact (fcChannels I O) := winSDP_compact
  apply h.image
  apply continuous_pi
  intro i
  have hc : Continuous (fun C : Sq (I × O) => linearOfChoi C (Z i)) := by
    apply continuous_matrix
    intro a b
    change Continuous (fun C : Sq (I × O) => ∑ z, ∑ w, Z i z w * C (z,a) (w,b))
    fun_prop
  exact (hc.const_smul (p i : ℂ)).sub (continuous_const (y := B i))

theorem channels_convex : Convex ℝ (fcChannels I O) := by
  rintro C ⟨hc,tc⟩ D ⟨hd,td⟩ a b ha hb ab
  refine ⟨(hc.smul ha).add (hd.smul hb), fun i j => ?_⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, Finset.sum_add_distrib,
    ← Finset.smul_sum, tc, td, ← add_smul, ab, one_smul]

theorem image_convex : Convex ℝ (weightedImage Z B p) := by
  rintro _ ⟨C,hc,rfl⟩ _ ⟨D,hd,rfl⟩ a b ha hb ab
  refine ⟨a • C + b • D, channels_convex hc hd ha hb ab, ?_⟩
  funext i
  have e : linearOfChoi (a • C + b • D) (Z i) =
      a • linearOfChoi C (Z i) + b • linearOfChoi D (Z i) := by
    ext j k : 1
    simp only [linearOfChoi, LinearMap.coe_mk, AddHom.coe_mk, of_apply,
      Matrix.add_apply, Matrix.smul_apply, mul_add, mul_smul_comm, Finset.sum_add_distrib,
      Finset.smul_sum]
  simp only [Pi.add_apply, Pi.smul_apply, e, smul_add, smul_sub,
    smul_comm (p i : ℂ) a, smul_comm (p i : ℂ) b]
  rw [sub_add_sub_comm, ← add_smul, ab, one_smul]

theorem image_iff :
    FcFits Z B p ↔ ∃ W ∈ weightedImage Z B p, W ≤ 0 := by
  rw [fcFits_choi]
  constructor
  · rintro ⟨⟨C,hc⟩, h⟩
    exact ⟨_, ⟨C,hc,rfl⟩, fun i => sub_nonpos.mpr (h i)⟩
  · rintro ⟨_,⟨C,hc,rfl⟩, h⟩
    exact ⟨⟨C,hc⟩, fun i => sub_nonpos.mp (h i)⟩

end ArcOrder
#print axioms ArcOrder.weightedImage
#print axioms ArcOrder.image_compact
#print axioms ArcOrder.channels_convex
#print axioms ArcOrder.image_convex
#print axioms ArcOrder.image_iff
