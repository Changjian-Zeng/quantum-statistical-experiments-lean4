import QuantumCommon.WeightListProduct
import QuantumCommon.WeightLower

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open scoped Kronecker
variable {τ : Type} [Fintype τ]
  {n m k : ℕ} {p q : Fin 2 → ℝ} {X Y : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ}

/-- A single register may have many distinct supported ratios. -/
def ratioGrid (u v : ℝ) (n m : ℕ) (z : Fin (n+1) × Fin (m+1)) : ℝ :=
  u ^ z.1.val * v ^ z.2.val

/-- A convenient choice of coordinates, with no normalization required. -/
def binaryFrame (X : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (p : Fin 2 → ℝ) : Prop :=
  X 0 = orbitDiag p ∧ 0 < p 1 ∧ p 1 < p 0 ∧ X 1 0 1 ≠ 0 ∧ ∀ i, X 1 i 0 ≠ 0

theorem grid_weights [Nonempty τ] (hx : binaryFrame X p) (hy : binaryFrame Y q)
    (hy1 : (Y 1).PosSemidef)
    {d : τ → ℝ} (hd : ∀ i, 0 < d i) {B : Matrix τ τ ℂ} (hb : B.PosDef)
    (n m : ℕ) :
    let w := letterWeights p (letterWeights q d m) n
    let C := tensorPowerMat (X 1) n ⊗ₖ (tensorPowerMat (Y 1) m ⊗ₖ B)
    ∃ R, maximalRatio w C R ∧
      weightList (ratioGrid (p 0 / p 1) (q 0 / q 1) n m) w C (weightMask w C R) := by
  obtain ⟨_,hp,hl,h01,hc⟩ := hx
  obtain ⟨_,hq,hl',h01',_⟩ := hy
  have hp' : ∀ i, 0 < p i := Fin.forall_fin_two.mpr ⟨hp.trans hl,hp⟩
  have hq' : ∀ i, 0 < q i := Fin.forall_fin_two.mpr ⟨hq.trans hl',hq⟩
  have hr : 1 < q 0 / q 1 := (one_lt_div hq).mpr hl'
  have hm : maximalRatio q (Y 1) (q 0 / q 1) := by
    refine ⟨⟨0,1,h01',rfl⟩,?_⟩
    intro i j _
    simpa using (orbit_ratio_max hq hl' (fun _ : Fin 1 => i) (fun _ => j)).1
  obtain ⟨R,hR⟩ := weight_max_exists hd hb
  obtain ⟨hmax,hpr⟩ := word_profile hq' hd hy1 hb hr hm hR m
  have hqpos := letterWeights_pos hq' hd m
  obtain ⟨hh,he⟩ := weight_max_product
    (fun x : Fin n → Fin 2 => Finset.prod_pos (s := Finset.univ) (fun i _ => hp' (x i)))
    hqpos (weight_qubit_max hp hl h01 n) hmax
  refine ⟨_,hh,?_⟩
  erw [he]
  unfold ratioGrid
  apply weight_list_qubit hp hl h01 hc n (g := fun i : Fin (m+1) => (q 0 / q 1)^i.val)
  intro v hv hn s hs i
  exact hpr v hv hn s hs i.val (Nat.le_of_lt_succ i.isLt)

end QuantumCommon
