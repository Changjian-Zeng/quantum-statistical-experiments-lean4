import BridgeAudit
noncomputable section
namespace RegularBridge
open Matrix QuantumCommon QCert BlockDiagMemory WindowBridge
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {I O E : Type} [Fintype I] [Fintype O] [Fintype E]
    [DecidableEq I] [DecidableEq O]
    {R : E → Matrix I O ℂ} {B : Sq I} {Z : Fin 2 → Sq I} {X : Fin 2 → Sq O}

def kraus_channel (R : E → Matrix I O ℂ) (hr : ∑ j, (R j)ᴴ*R j = 1) : CPTPMap O I where
  krausLen := Fintype.card E
  kraus := fun i => R ((Fintype.equivFin E).symm i)
  trace_preserving := by
    rw [← (Fintype.equivFin E).sum_comp]
    simpa only [Equiv.symm_apply_apply] using hr

theorem kraus_channel_apply (hr : ∑ j, (R j)ᴴ*R j = 1) (Y : Sq O) :
    (kraus_channel R hr).apply Y = ∑ j, R j * Y * (R j)ᴴ := by
  unfold kraus_channel CPTPMap.apply CPMap.apply
  rw [← (Fintype.equivFin E).sum_comp]
  simp only [Equiv.symm_apply_apply]

omit [DecidableEq O] in
theorem compress_normal (hb : B.IsHermitian) (hn : B*(∑ j, R j*(R j)ᴴ)*B = 1) :
    ∑ j, ((R j)ᴴ*B)ᴴ*((R j)ᴴ*B) = 1 := by
  rw [Matrix.mul_sum,Matrix.sum_mul] at hn
  simpa only [conjTranspose_mul,conjTranspose_conjTranspose,hb.eq,Matrix.mul_assoc] using hn

omit [Fintype E] [Fintype O] [DecidableEq O] in
theorem compress_recover {M Y : Sq I} (hn : B*M*B = 1) (hc : B*Y = Y*B) :
    (B*Y*B)*M = Y := by
  have b : B*(B*M) = 1 := mul_eq_one_comm.mp hn
  rw [hc,Matrix.mul_assoc,Matrix.mul_assoc,b,Matrix.mul_one]

theorem exact_pair_of (hr : ∑ j, (R j)ᴴ*R j = 1) (hb : B.IsHermitian)
    (hn : B*(∑ j, R j*(R j)ᴴ)*B = 1)
    (hu : ∀ i, (B*Z i*B)*(∑ j,R j*(R j)ᴴ) = Z i)
    (he : ∀ i j, R j*X i = (B*Z i*B)*R j) :
    Exact Z X ∧ Exact X Z ∧ ((∀ i, IsQuantumState (Z i)) → ∀ i, IsQuantumState (X i)) := by
  let C := kraus_channel (fun j => (R j)ᴴ*B) (compress_normal hb hn)
  have hC (i : Fin 2) : C.apply (Z i) = X i := by
    dsimp only [C]
    rw [kraus_channel_apply]
    calc
      _ = ∑ j, ((R j)ᴴ*R j)*X i := by
        apply Finset.sum_congr rfl
        intro j _
        rw [conjTranspose_mul,conjTranspose_conjTranspose,hb.eq,
          Matrix.mul_assoc (R j)ᴴ (R j),he]
        simp only [Matrix.mul_assoc]
      _ = X i := by rw [← Matrix.sum_mul,hr,Matrix.one_mul]
  refine ⟨⟨C,hC⟩,⟨kraus_channel R hr,?_⟩,?_⟩
  · intro i
    rw [kraus_channel_apply]
    simpa only [he,Matrix.mul_assoc,← Matrix.mul_sum] using hu i
  · intro hz i
    rw [← hC i]
    exact C.apply_isQuantumState (hz i)

theorem exact_pair (hr : ∑ j, (R j)ᴴ*R j = 1) (hb : B.IsHermitian)
    (hn : B*(∑ j, R j*(R j)ᴴ)*B = 1) (hc : ∀ i, B*Z i = Z i*B)
    (he : ∀ i j, R j*X i = (B*Z i*B)*R j) :
    Exact Z X ∧ Exact X Z ∧ ((∀ i, IsQuantumState (Z i)) → ∀ i, IsQuantumState (X i)) :=
  exact_pair_of hr hb hn (fun i => compress_recover hn (hc i)) he

end RegularBridge
#print axioms RegularBridge.kraus_channel
#print axioms RegularBridge.kraus_channel_apply
#print axioms RegularBridge.compress_normal
#print axioms RegularBridge.compress_recover
#print axioms RegularBridge.exact_pair_of
#print axioms RegularBridge.exact_pair
