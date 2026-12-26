import PairAxis
noncomputable section
namespace SpinPair

open Finset GroupSampling GroupLocality GroupDifference SegmentProjection SegmentSupport
open GroupWidth NearWindow Real
open scoped InnerProductSpace ComplexOrder
set_option maxHeartbeats 2000000

def tile {M N : ℕ} (x : Fin M → ℝ) (y : Fin N → ℝ)
    (X : Fin M → Fin N → ℂ) (i : Fin M) (j : Fin N) : ℂ :=
  (x i:ℂ) * (y j:ℂ) * X i j

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {e f : ℤ → E} {U V : E →L[ℂ] E} {n M N p : ℕ} [NeZero M] [NeZero N] [NeZero p]
  {κ d δ J S T : ℝ} {w : Fin M → ℝ} {h : Fin N → ℝ}
  {R : Fin M → Fin N → ℝ} {X : Fin M → Fin N → ℂ}

theorem tail_tile (g : Profile n p κ d δ J S T)
    (le : Standard M p e) (ri : Standard N p f)
    (mix : ∀ i j, 0 ≤ mixed R i j)
    (l : ∀ i, R i 0 ≤ exp (-(κ*d*sqrt (i.val/(n:ℝ)))))
    (r : ∀ j, R 0 j ≤ exp (-(κ*d*sqrt (j.val/(n:ℝ)))))
    (nz : ∀ (i : Fin M) (j : Fin N), ⟪weighted p e i, weighted p f j⟫_ℂ ≠ 0)
    (quo : ∀ i j, X i j / ⟪weighted p e i, weighted p f j⟫_ℂ = (R i j : ℂ))
    (hw : ∀ i, 0 ≤ w i) (hh : ∀ j, 0 ≤ h j)
    (bl : SpinGrouped.BandBound p e w U) (br : SpinGrouped.BandBound p f h V)
    {x : Fin M → ℝ} {y : Fin N → ℝ} (hx : Eligible S T x) (hy : Eligible S T y) :
    SpinGrouped.Realizes w h (tile x y X) 2 δ U V := by
  let G := fun z : Fin p × Fin p => segment M z.1
  let H := fun z : Fin p × Fin p => segment N z.2
  let A := fun z : Fin p × Fin p => block (m:=M) e z.1
  let B := fun z : Fin p × Fin p => block (m:=N) f z.2
  let a := fraction (M:=M) κ d n J
  let b := fraction (M:=N) κ d n J
  have cx (i : Fin M) (j : Fin N) : tile x y X i j =
      jointAverage G H A B mass i j *
      (∑ z, star ((x i:ℂ) * rowRoot R i z) * ((y j:ℂ) * colRoot R j z)) := by
    have sum : ∑ z, star ((x i:ℂ) * rowRoot R i z) * ((y j:ℂ) * colRoot R j z) =
        (x i:ℂ) * (y j:ℂ) * (R i j:ℂ) := by
      rw [← root_pair mix i j,mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [star_mul,Complex.star_def,Complex.conj_ofReal]
      ring
    unfold G H A B
    rw [sum,mean_inner,triangle_mean,triangle_mean,tile,(div_eq_iff (nz i j)).mp (quo i j)]
    unfold weighted
    ring
  have loc : LocalRealizes (band p e) (band p f) (tile x y X) δ δ (width G a + width H b) :=
    local_tables (fun i z => (x i:ℂ) * rowRoot R i z) (fun j z => (y j:ℂ) * colRoot R j z)
      G H A B (a:=a) (b:=b)
      (fraction_pos g.sum _ _ _) (fraction_le g.sum g.sharp g.loss _)
      (fraction_pos g.sum _ _ _) (fraction_le g.sum g.sharp g.loss _)
      g.small.le g.small.le
      (fun i => g.axis hx i _ ((row_norm mix i).trans_le (l i)))
      (fun j => g.axis hy j _ ((col_norm mix j).trans_le (r j)))
      (fun z => block_contracting le z.1) (fun z => block_contracting ri z.2)
      (fun z i => in_band e z.1 i) (fun z j => in_band f z.2 j) mass_nonneg mass_total cx
  have np : 0 < (n:ℝ) := by exact_mod_cast g.size
  have k : width G a + width H b ≤ 2 := Nat.add_le_add
    (width_one (D:=Fin p × Fin p) Prod.fst M g.sum g.sharp g.loss np g.bound)
    (width_one (D:=Fin p × Fin p) Prod.snd N g.sum g.sharp g.loss np g.bound)
  obtain ⟨K,P,Q,pa,pb,t,rk,_,_,la,lb⟩ := loc.band_order g.upper g.upper
  exact ⟨_,inferInstance,P,Q,pa,pb,t,fun z => (rk z).trans k,
    bl.output hw (compare le P la),br.output hh (compare ri Q lb)⟩

end SpinPair
