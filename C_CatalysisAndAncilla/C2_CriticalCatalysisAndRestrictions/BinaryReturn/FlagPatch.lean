import PatchSlope

noncomputable section
namespace FlagSplice
open Real Matrix QuantumFlags FlagSlopes Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2200000
variable {I J O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ} {n j : ℕ → ℕ} {x : ℝ} {f : ℝ → ℝ}

open FlagMixture FlagCompletion

def LatticeRows (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (J : Type) (_ : Fintype J) (m : J → ℕ)
    (D : Chart J I) (A B : Chart J O) (s : ℝ → ℝ) (h r : ℝ),
    Continuous s ∧ D.smooth ∧ A.smooth ∧ B.smooth ∧ 0 < r ∧ 0 < h ∧ |exp h-1| < ε ∧
    Common X Y D A B ∧
    (∀ t ∈ Set.Icc (0:ℝ) 1, (r+r+r) • (1 : Matrix I I ℂ) ≤
      1 - ∑ i, (D.up i t + D.down i t)) ∧
    LocalRows s h m A U V ∧ LocalRows (fun t => s t-1) h m B V V

theorem lattice_return (hx : X.PosSemidef) (hy : Y.PosSemidef) (ne : X ≠ Y)
    (tx : X.trace = 1) (ty : Y.trace = 1) (tu : U.trace = 1) (tv : V.trace = 1)
    (hv : V.PosSemidef) (p : LatticeRows X Y U V) :
    HasClassicalReturn X Y U V := by
  obtain ⟨ε,he,g⟩ := slope_return hx hy ne tx ty tu tv hv
  obtain ⟨J,f,m,D,A,B,s,h,r,hs,hd,ha,hb,hr,hh,k,c,e,l,u⟩ := p ε he
  exact g hs hd ha hb hr hh k c e l u

def LatticePath (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) :=
  ∀ d : ℝ, 0 < d → d < 1 → LatticeRows X Y (blend d U V) V

theorem path_return (hx : X.PosSemidef) (hy : Y.PosSemidef) (ne : X ≠ Y)
    (tx : X.trace = 1) (ty : Y.trace = 1) (hu : U.PosSemidef) (hv : V.PosSemidef)
    (tu : U.trace = 1) (tv : V.trace = 1) (p : LatticePath X Y U V) :
    (∀ d : ℝ, 0 < d → d < 1 → HasClassicalReturn X Y (blend d U V) V) ∧
    Extended (ClassicalPair X Y) U V ∧ Extended (Pure X Y) U V ∧
    ∀ t, WeakAt X Y U V V t := by
  have tr (d : ℝ) : (blend d U V).trace = 1 := by
    simp only [blend,trace_add,trace_smul,tu,tv,← add_smul,sub_add_cancel,one_smul]
  have a (d : ℝ) (hd : 0 < d) (b : d < 1) :=
    lattice_return hx hy ne tx ty (tr d) tv hv (p d hd b)
  have q : FlagCriteria.Approximate (fun T => HasClassicalReturn X Y T V) U := by
    intro δ hδ
    let d := min δ (1/2)
    have h : 0 < d := lt_min hδ (by norm_num)
    have b : d < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have e : blend d U V - U = d • V - d • U := by
      rw [blend,sub_smul,one_smul]
      abel
    refine ⟨blend d U V,(hu.smul (sub_nonneg.mpr b.le)).add (hv.smul h.le),tr d,?_,a d h b⟩
    have t := trace_abs_difference (hv.smul h.le) (hu.smul h.le)
    simp only [trace_smul,Complex.real_smul,Complex.ofReal_re,tu,tv,mul_one] at t
    rw [e]
    exact le_trans (by linarith only [t] : _ ≤ d) (min_le_left _ _)
  exact ⟨a,(classical_iff hu tu).mpr q,extended_of_path hu hv tu tv
    (fun d h b => classical_to_pure _ _ _ _ (a d h b)),classical_weak hy tx ty tv q V⟩

#print axioms chart_return
#print axioms slope_return
#print axioms lattice_return
#print axioms path_return

end FlagSplice
