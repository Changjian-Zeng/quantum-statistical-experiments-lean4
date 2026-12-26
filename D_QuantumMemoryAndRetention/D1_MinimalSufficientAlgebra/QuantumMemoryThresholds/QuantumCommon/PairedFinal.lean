import QuantumCommon.PairedAux

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


open QuantumCat
open scoped Kronecker
variable {d : ℕ} {A P : Matrix (Fin d) (Fin d) ℂ}

/-- The columns of V span exactly the intersection. The two products
VᴴF are the inverses of the shorted rows on that space. -/
theorem intersection_memory_lower [NeZero d] {r n k a : ℕ}
    (Y : Fin 2 → Matrix (Fin d) (Fin d) ℂ) (hy : ∀ i, (Y i).PosSemidef)
    (V : Matrix (Fin d) (Fin r) ℂ) (F : Fin 2 → Matrix (Fin d) (Fin r) ℂ)
    (hv : Vᴴ * V = 1) (hf : ∀ i, Y i * F i = V)
    (hw : ∀ x, (∀ i, ∃ z, Y i *ᵥ z = x) → V *ᵥ (Vᴴ *ᵥ x) = x)
    (hne : (Vᴴ * F 0) * (Vᴴ * F 1) ≠ (Vᴴ * F 1) * (Vᴴ * F 0))
    (D : Experiment 2 a) (hd : IsPairwiseNonOrthogonal D)
    (h : ViaMemory k (fun i => tensorPowerMat (Y i) n ⊗ₖ D i)
      (fun i => tensorPowerMat (Y i) n ⊗ₖ D i)) : n+1 ≤ k := by
  let _ : NeZero a := ⟨hd.1.ne'⟩
  have hpd (i) := (zero_psd_iff _).mp (hd.2.1 i).1
  have hnd : D 0 * D 1 ≠ 0 := by
    intro he
    have hh := hd.2.2 0 1
    rw [he,trace_zero,Complex.zero_re] at hh
    exact lt_irrefl _ hh
  obtain ⟨P,hP⟩ := layer_support_pair Y hy
  obtain ⟨m,hm,U,H,R,c,B,hR,hh,hu,hr,hc,hg,hb,he⟩ := pair_auxiliary D hpd hnd
  let _ : NeZero m := ⟨hm.ne'⟩
  exact single_layer_lower V F U H hy hpd hP hR hf hh hv hu hr
    (layer_intersection hP hw) hc hg hb he hne h

theorem layer_solution_independent {r : ℕ} {V F G : Matrix (Fin d) (Fin r) ℂ}
    (ha : A.IsHermitian) (hf : A * F = V) (hg : A * G = V) :
    Vᴴ * F = Vᴴ * G := by
  calc
    _ = Fᴴ * V := by rw [← hf,conjTranspose_mul,ha.eq,Matrix.mul_assoc]
    _ = Vᴴ * G := by rw [← hf,conjTranspose_mul,ha.eq,Matrix.mul_assoc,hg,hf]

end QuantumCommon
