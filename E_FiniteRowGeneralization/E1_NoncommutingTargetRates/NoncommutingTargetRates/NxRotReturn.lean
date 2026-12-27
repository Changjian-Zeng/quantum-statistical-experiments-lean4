import NxRotDegree

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing ChebyshevSelector
  SupportCompletion CentralTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m g l : ℕ} {T D U Q I J : Type} [Fintype D] [DecidableEq D]
    [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {V : T → Sq D}

theorem rot_rows (m : ℕ) (f : PathFrame D U Q) :
    FrameWord m f.v * (FrameWord m f.v)ᴴ = 1 := by
  rw [word_frame_star,word_frame_mul,f.row]
  exact tensorPowerMat_one m

theorem rot_pass (m : ℕ) (f : PathFrame D U Q) (P : Sq D) :
    Tens m P * FrameWord m f.v = FrameWord m f.v * Tens m (f.vᴴ * P * f.v) := by
  have hh : f.v * (f.vᴴ * P * f.v) = P * f.v := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,f.row,Matrix.one_mul]
  exact (frame_pass_slot f.v (fun _ : Fin m => f.vᴴ * P * f.v) (fun _ => P)
    (fun _ => hh)).symm

theorem rot_rare (m l : ℕ) (f : PathFrame D U Q) (P : Sq D) :
    RareProj (f.vᴴ * P * f.v) m l * ((FrameWord m f.v)ᴴ * RareProj P m l) =
      (FrameWord m f.v)ᴴ * RareProj P m l := by
  obtain ⟨_,_,hr⟩ := ortho_spec (rareSpace P m l)
  obtain ⟨_,he,hQ⟩ := ortho_spec (rareSpace (f.vᴴ*P*f.v) m l)
  have hh := frame_pull_rare f P hr.le
  have hz := fix_mul _ he _ (hh.trans hQ.ge)
  have hk := congrArg (fun A => A * (FrameWord m f.v)ᴴ) hz
  rw [Matrix.mul_assoc _ (_ * FrameWord m f.v),Matrix.mul_assoc _ (FrameWord m f.v),
    rot_rows m f,Matrix.mul_one] at hk
  exact hk

theorem rot_fix (f : PathFrame D U Q) (P : Sq D) (M : Sq (Fin m → U ⊕ Q))
    (h : Tens m (f.vᴴ*P*f.v) * M * RareProj (f.vᴴ*P*f.v) m l =
      M * RareProj (f.vᴴ*P*f.v) m l) :
    Tens m P * (FrameWord m f.v * M * (FrameWord m f.v)ᴴ) * RareProj P m l =
      FrameWord m f.v * M * (FrameWord m f.v)ᴴ * RareProj P m l := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,rot_pass,Matrix.mul_assoc _ (FrameWord m f.v)ᴴ,
    Matrix.mul_assoc _ (FrameWord m f.v)ᴴ,← rot_rare m l f P]
  rw [Matrix.mul_assoc _ (Tens m _),Matrix.mul_assoc (FrameWord m f.v),
    ← Matrix.mul_assoc _ (RareProj _ m l),h]
  simp only [Matrix.mul_assoc]

theorem rot_channel (A : Matrix D I ℂ) (hc : Aᴴ * A = 1) (hr : A*Aᴴ = 1)
    (F : CPTPMap I I) :
    ∃ G : CPTPMap D D, ∀ k, ∃ j, G.kraus k = A * F.kraus j * Aᴴ := by
  let K := fun j => A * F.kraus j * Aᴴ
  have h (j : Fin F.krausLen) : (K j)ᴴ * K j = A * ((F.kraus j)ᴴ * F.kraus j) * Aᴴ := by
    unfold K
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Aᴴ A,hc,Matrix.one_mul]
  have hh : ∑ j, (K j)ᴴ * K j = 1 := by
    simp only [h,← Matrix.sum_mul,← Matrix.mul_sum,F.trace_preserving,Matrix.mul_one,hr]
  exact ⟨⟨⟨F.krausLen,K⟩,hh⟩,fun k => ⟨k,rfl⟩⟩

end NoncommutingTargetRates
