import QuantumCommon.WinFaceSwapBasis
import QuantumCommon.WinFaceSwapCount

/-! The same channel in new support coordinates passes every signed
test at the same scale and uses the same number of Kraus operators. -/

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1800000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {u : WinFace X} {v : WinFace Y}
    {Ψ : CPTPMap u.W v.W} {c : ℝ}

theorem winFace_swap_count (u' : WinFace X) (v' : WinFace Y) (h : WinMeets u v Ψ c) :
    ∃ Φ : CPTPMap u'.W v'.W, WinMeets u' v' Φ c ∧ Φ.krausLen = Ψ.krausLen ∧
      winKrausCount Φ = winKrausCount Ψ := by
  obtain ⟨T,ht,ht',hu,hx⟩ := winFaceSwap_basis u u'
  obtain ⟨R,hr',hr,hv,hy⟩ := winFaceSwap_basis v v'
  obtain ⟨Φ,hΦ,hZ,hF⟩ := winFaceSwap_channel Ψ ht hr
  have he : T * u'.core * Tᴴ = u.core := by
    rw [← hx,← Matrix.mul_assoc,← Matrix.mul_assoc,ht',Matrix.one_mul,
      Matrix.mul_assoc,ht',Matrix.mul_one]
  refine ⟨Φ,⟨?_,h.2.1,?_⟩,hΦ,winFaceSwap_count ht ht' hr hr' hZ⟩
  · rw [hZ,he,h.1,hy]
  intro s hl hu' hn
  have h₁ : u'.columnᴴ * mpow (X 0) (-s) * u'.column =
      Tᴴ * (u.columnᴴ * mpow (X 0) (-s) * u.column) * T := by
    rw [← hu,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have h₂ : v'.columnᴴ * mpow (Y 0) (-s) * v'.column =
      Rᴴ * (v.columnᴴ * mpow (Y 0) (-s) * v.column) * R := by
    rw [← hv,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [h₁,h₂,hF]
  have hm := (h.2.2 s hl hu' hn).conjTranspose_mul_mul_same T
  rwa [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_smul,Matrix.smul_mul] at hm

theorem winFace_swap (u' : WinFace X) (v' : WinFace Y) (h : WinMeets u v Ψ c) :
    ∃ Φ : CPTPMap u'.W v'.W, WinMeets u' v' Φ c ∧ Φ.krausLen = Ψ.krausLen := by
  obtain ⟨Φ,hΦ,he,_⟩ := winFace_swap_count u' v' h
  exact ⟨Φ,hΦ,he⟩

theorem winFace_swap_iff (u u' : WinFace X) (v v' : WinFace Y) (c : ℝ) (k : ℕ) :
    (∃ Ψ : CPTPMap u.W v.W, WinMeets u v Ψ c ∧ Ψ.krausLen = k) ↔
    (∃ Φ : CPTPMap u'.W v'.W, WinMeets u' v' Φ c ∧ Φ.krausLen = k) := by
  constructor
  · rintro ⟨Ψ,hΨ,rfl⟩
    exact winFace_swap u' v' hΨ
  · rintro ⟨Φ,hΦ,rfl⟩
    exact winFace_swap u v hΦ

end QuantumCommon
