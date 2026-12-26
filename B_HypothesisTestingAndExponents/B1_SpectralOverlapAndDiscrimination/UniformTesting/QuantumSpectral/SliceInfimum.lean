import QuantumSpectral.SliceStrict
import QuantumSpectral.SliceExact
import QuantumSpectral.SliceUpper
import QuantumSpectral.SliceDirectPSD
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder Topology Matrix.Norms.Frobenius
variable {m : ℕ} {S R : Set (Space m)} {d r t c : ℝ}

theorem ExactSlice.bounded (k : IsCompact (S ∪ R)) (e : ExactSlice S R t) :
    BoundedSplit S R t := by
  obtain ⟨f,hf,l,r⟩ := e
  obtain ⟨C,hc,large⟩ := uniform_bound k hf
  refine ⟨C+2,by positivity,?_⟩
  intro ε he
  obtain ⟨p,hp,a⟩ := hf (min ε 1) (lt_min he one_pos)
  have big (Z) (hz : Z ∈ S ∪ R) : ‖p Z‖ ≤ C+1 := by
    linarith [norm_sub_norm_le (p Z) (f Z),a Z hz,large Z hz,min_le_right ε 1]
  refine ⟨p,hp,fun Z hz => by linarith [big Z (.inl hz)],fun Z hz => ?_,?_,?_⟩
  · have h := norm_sub_le (1:ℂ) (p Z)
    rw [norm_one] at h
    linarith [big Z (.inr hz)]
  · intro Z hz h
    simpa only [l Z hz h,sub_zero] using (a Z (.inl hz)).trans (min_le_left ε 1)
  · intro Z hz h
    rw [norm_sub_rev]
    simpa only [r Z hz h] using (a Z (.inr hz)).trans (min_le_left ε 1)

theorem exact_above_psd (ks : IsCompact S) (kr : IsCompact R)
    (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosSemidef) (hr : ∀ Y ∈ R, Y.PosSemidef) (hc : 0 < c) (ht : c < t)
    (h : LossBound S R d r c) :
    ExactSlice (leftDomain (rootAt d '' S)) (rightDomain (rootAt r '' R)) t := by
  obtain ⟨B,hB,k,dec⟩ := slice_back_psd ks kr ns nr hs hr d r hc h
  obtain ⟨M,hm,top⟩ := slice_trace_bound (root_compact_psd d ks hs) (root_compact_psd r kr hr)
  exact exactSlice_of_summable (hc.trans ht) hm.le top (b:=fun n => B*((n:ℝ)+1)^k*c^n)
    (fun n => by positivity) dec (series_summable hc ht hB k)

theorem strict_exact_psd (ks : IsCompact S) (kr : IsCompact R)
    (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosSemidef) (hr : ∀ Y ∈ R, Y.PosSemidef) (d r c : ℝ) :
    (∃ q : ℝ, 0 < q ∧ q < c ∧ LossBound S R d r q) ↔
      ∃ t : ℝ, 0 < t ∧ t < c ∧
        ExactSlice (leftDomain (rootAt d '' S)) (rightDomain (rootAt r '' R)) t := by
  constructor
  · rintro ⟨q,p,hq,h⟩
    obtain ⟨t,l,u⟩ := exists_between hq
    exact ⟨t,p.trans l,u,exact_above_psd ks kr ns nr hs hr p l h⟩
  rintro ⟨t,p,ht,h⟩
  exact (strict_split_psd ks kr ns nr hs hr d r c).mpr
    ⟨t,p,ht,h.bounded ((left_compact (root_compact_psd d ks hs)).union
      (right_compact (root_compact_psd r kr hr)))⟩

theorem limsup_exact_psd (ks : IsCompact S) (kr : IsCompact R)
    (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosSemidef) (hr : ∀ Y ∈ R, Y.PosSemidef) (d r : ℝ) (hc : 0 < c) :
    limsup (fun n : ℕ => (blockLoss S R d r n)^(1/(n:ℝ))) atTop < c^2 ↔
      ∃ t : ℝ, 0 < t ∧ t < c ∧
        ExactSlice (leftDomain (rootAt d '' S)) (rightDomain (rootAt r '' R)) t :=
  (limsup_iff_lossBound_psd ks kr ns nr hs hr d r hc).trans
    (strict_exact_psd ks kr ns nr hs hr d r c)

theorem cut_infimum {a : ℝ} {P : ℝ → Prop} (ha : 0 ≤ a)
    (h : ∀ c : ℝ, 0 < c → (a < c^2 ↔ ∃ t : ℝ, 0 < t ∧ t < c ∧ P t)) :
    a = sInf {u : ℝ | ∃ t : ℝ, 0 < t ∧ P t ∧ u = t^2} := by
  let D := {u : ℝ | ∃ t : ℝ, 0 < t ∧ P t ∧ u = t^2}
  have bd : BddBelow D := ⟨0,by rintro _ ⟨t,_,_,rfl⟩; exact sq_nonneg t⟩
  obtain ⟨w,hw,_,pw⟩ := (h (a+1) (by positivity)).mp (by nlinarith [sq_nonneg a])
  apply le_antisymm
  · apply le_csInf (show D.Nonempty from ⟨w^2,w,hw,pw,rfl⟩)
    rintro _ ⟨t,ht,p,rfl⟩
    by_contra! g
    have pt := (Real.lt_sqrt ht.le).mpr g
    have hh := (h (Real.sqrt a) (ht.trans pt)).mpr ⟨t,ht,pt,p⟩
    rw [Real.sq_sqrt ha] at hh
    exact lt_irrefl _ hh
  · change sInf D ≤ a
    by_contra! g
    obtain ⟨t,ht,lt,p⟩ := (h (Real.sqrt (sInf D)) (Real.sqrt_pos.mpr (ha.trans_lt g))).mp
      (by rwa [Real.sq_sqrt (ha.trans g.le)])
    exact ((Real.lt_sqrt ht.le).mp lt).not_ge (csInf_le bd ⟨t,ht,p,rfl⟩)

theorem exact_inf_psd (ks : IsCompact S) (kr : IsCompact R)
    (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosSemidef) (hr : ∀ Y ∈ R, Y.PosSemidef) (d r : ℝ) :
    limsup (fun n : ℕ => (blockLoss S R d r n)^(1/(n:ℝ))) atTop =
      sInf {u : ℝ | ∃ t : ℝ, 0 < t ∧
        ExactSlice (leftDomain (rootAt d '' S)) (rightDomain (rootAt r '' R)) t ∧ u=t^2} := by
  apply cut_infimum _ (fun _ h => limsup_exact_psd ks kr ns nr hs hr d r h)
  apply le_limsup_of_le (rootBound_psd ks kr ns nr hs hr d r)
  intro b hb
  obtain ⟨n,h⟩ := hb.exists
  exact (Real.rpow_nonneg (blockLoss_nonneg_psd ks kr ns nr hs hr d r n) _).trans h

variable {I J : Type} [Nonempty I] [Nonempty J]
  {X : I → Space m} {Y : J → Space m}
  (kx : IsCompact (range X)) (ky : IsCompact (range Y))
  (hx : ∀ i, (X i).PosSemidef) (hy : ∀ j, (Y j).PosSemidef)

include kx ky hx hy


theorem direct_exact_psd (d r : ℝ) :
    (d:EReal) < compactRate X Y false r ↔
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧
        ExactSlice (leftDomain (rootAt d '' range X)) (rightDomain (rootAt r '' range Y)) t :=
  (direct_loss_psd kx ky hx hy d r).trans (strict_exact_psd kx ky (range_nonempty X) (range_nonempty Y)
    (forall_mem_range.mpr hx) (forall_mem_range.mpr hy) d r 1)

theorem direct_quadratic_psd (d r : ℝ) :
    (d:EReal) < compactRate X Y false r ↔
      ∃ q : ℝ, 0 < q ∧ q < 1 ∧
        QuadraticSlices (leftDomain (rootAt d '' range X)) (rightDomain (rootAt r '' range Y)) q := by
  rw [direct_loss_psd kx ky hx hy]
  exact exists_congr fun _ => and_congr_right fun hc => and_congr_right fun _ =>
    (quadratic_iff_loss_psd kx ky (range_nonempty X) (range_nonempty Y)
    (forall_mem_range.mpr hx) (forall_mem_range.mpr hy) d r hc).1

end QuantumSpectral

#print axioms QuantumSpectral.ExactSlice.bounded
#print axioms QuantumSpectral.exact_above_psd
#print axioms QuantumSpectral.strict_exact_psd
#print axioms QuantumSpectral.limsup_exact_psd
#print axioms QuantumSpectral.cut_infimum
#print axioms QuantumSpectral.exact_inf_psd
#print axioms QuantumSpectral.direct_exact_psd
#print axioms QuantumSpectral.direct_quadratic_psd
