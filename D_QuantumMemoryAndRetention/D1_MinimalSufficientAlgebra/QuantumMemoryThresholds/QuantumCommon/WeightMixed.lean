import QuantumCommon.WeightGrid
import QuantumCommon.WeightArithmetic
import QuantumCommon.WeightRotate
import QuantumCommon.OrbitCatalyst

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open scoped Kronecker
variable {τ : Type} [Fintype τ] [DecidableEq τ]
  {n m k : ℕ} {p q : Fin 2 → ℝ} {X Y : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ}

def pairedPowers (X Y : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (n m : ℕ) (i : Fin 2) :=
  tensorPowerMat (X i) n ⊗ₖ tensorPowerMat (Y i) m

theorem grid_rank_bound [Nonempty τ] (hx : binaryFrame X p) (hy : binaryFrame Y q)
    (hy1 : (Y 1).PosSemidef) (D : Fin 2 → Matrix τ τ ℂ)
    (ha : (D 0).PosDef) (hb : (D 1).PosDef)
    (h : RankExact k (fun i => pairedPowers X Y n m i ⊗ₖ D i)
      (fun i => pairedPowers X Y n m i ⊗ₖ D i)) :
    (Finset.univ.image (ratioGrid (p 0 / p 1) (q 0 / q 1) n m)).card ≤ k := by
  obtain ⟨d,V,hv,hd,hpos,hbV⟩ := orbit_aux_diag ha hb
  let Z := fun i => tensorPowerMat (X i) n ⊗ₖ
    (tensorPowerMat (Y i) m ⊗ₖ (Vᴴ * D i * V))
  have hz : RankExact k Z Z := by
    simpa only [one_mul,mul_one,conjTranspose_one,Z] using
      weight_rotate_three (fun i => tensorPowerMat (X i) n)
        (fun i => tensorPowerMat (Y i) m) D 1 1 V (by simp) (by simp) hv h
  have hdZ : Z 0 = diagonal fun i => (letterWeights p (letterWeights q d m) n i : ℂ) := by
    unfold Z
    rw [hx.1,hy.1,orbitDiag,orbitDiag,hd,product_weight_diag,product_weight_diag]
  have hp : ∀ i, 0 < p i := Fin.forall_fin_two.mpr ⟨hx.2.1.trans hx.2.2.1,hx.2.1⟩
  have hq : ∀ i, 0 < q i := Fin.forall_fin_two.mpr ⟨hy.2.1.trans hy.2.2.1,hy.2.1⟩
  have hw := letterWeights_pos hp (letterWeights_pos hq hpos m) n
  obtain ⟨_,hm,hprof⟩ := grid_weights hx hy hy1 hpos hbV n m
  obtain ⟨ht,hs⟩ := weight_list_scale hw hm hprof
  obtain ⟨_,L,hu,hk,hc⟩ := rankExact_weight Z 0 1 hw hdZ hz
  rw [hdZ] at hc
  have hf (i) : 0 < ratioGrid (p 0 / p 1) (q 0 / q 1) n m i :=
    mul_pos (pow_pos (div_pos (hp _) (hp _)) _) (pow_pos (div_pos (hq _) (hq _)) _)
  exact weight_list_image_rank hw hf ht hs L hu hk hc

theorem grid_optional_lower {d : ℕ} (hx : binaryFrame X p) (hy : binaryFrame Y q)
    (hX : ∀ i, (X i).PosDef) (hY : ∀ i, (Y i).PosDef)
    (tx : ∀ i, (X i).trace = 1) (ty : ∀ i, (Y i).trace = 1)
    (D : QuantumCat.Experiment 2 d) (hd : QuantumCat.IsPairwiseNonOrthogonal D)
    (h : RankExact k (fun i => pairedPowers X Y n m i ⊗ₖ D i)
      (fun i => pairedPowers X Y n m i ⊗ₖ D i)) :
    (Finset.univ.image (ratioGrid (p 0 / p 1) (q 0 / q 1) n m)).card ≤ k := by
  have ht (i) : (pairedPowers X Y n m i).trace = 1 := by
    rw [pairedPowers,trace_kronecker,tensorPowerMat_trace,tensorPowerMat_trace,
      tx,ty,one_pow,one_pow,one_mul]
  obtain ⟨l,hl,_,F,hF,hc,_⟩ := orbit_rank_compression (pairedPowers X Y n m)
    (fun i => (tensorPowerMat_posDef (hX i) n).kronecker (tensorPowerMat_posDef (hY i) m))
    ht D hd h
  let _ : Nonempty (Fin l) := ⟨⟨0,hl⟩⟩
  exact grid_rank_bound hx hy (hY 1).posSemidef F (hF 0).1 (hF 1).1 hc

end QuantumCommon
