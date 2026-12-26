import QuantumSpectral.DiskBound

/-! Strict-window and direct-rate consequences of finite_disk_cut.
The two definitions of the direct exponent agree with no hidden analytic input. -/
noncomputable section
namespace QuantumSpectral.Interpolation
open QuantumSpectral Matrix Set Filter
open scoped MatrixOrder ComplexOrder Classical Matrix.Norms.Frobenius
variable {m : ℕ}
variable {I J : Type} [Nonempty I] [Nonempty J]
    {X : I → Space m} {Y : J → Space m}
    (kx : IsCompact (range X)) (ky : IsCompact (range Y))
    (hx : ∀ i, (X i).PosDef) (hy : ∀ j, (Y j).PosDef)

def diskRate (S R : Set (Space m)) (r : ℝ) : EReal :=
  ⨆ d : ℝ, ⨆ (_ : diskRadius S R d r < 1), (d:EReal)

include kx ky hx hy

theorem rate_to_disk (o : Bool) (d r : ℝ)
    (h : (d:EReal) < compactRate X Y o r) :
    diskRadius (range X) (range Y) d r < 1 := by
  obtain ⟨q,hq,q1,C,hc,occ⟩ := (compact_geometric kx ky hx hy o d r).mp h
  have hs : ∀ A ∈ range X, A.PosDef := by rintro _ ⟨i,rfl⟩; exact hx i
  have hr : ∀ B ∈ range Y, B.PosDef := by rintro _ ⟨j,rfl⟩; exact hy j
  obtain ⟨K,hK,outer,th⟩ := uniform_radii (root_compact d kx hs) (root_compact r ky hr)
    (root_units d hs) (root_units r hr)
  refine lt_of_le_of_lt (csSup_le (Set.insert_nonempty _ _) ?_) q1
  intro t ht
  rcases ht with h0 | ⟨pos,bad⟩
  · exact h0.trans_le hq.le
  by_contra! lt
  obtain ⟨a,lo,ha⟩ := exists_between ((div_lt_one pos).mpr lt)
  have pa : 0 < a := (div_pos hq pos).trans lo
  have g : q < a*t := (div_lt_iff₀ pos).mp lo
  obtain ⟨v,g1,g2⟩ := exists_between g
  let M := (2*(1+2*K*a/((1-a)*K⁻¹))^(2*m^2-2)+2)
  obtain ⟨n,de,hn,small⟩ :=
    (occ.frequent.and_eventually ((eventually_gt_atTop (0:ℕ)).and
      (eventual_power_le hq g1 0 (M*C)))).exists
  have u : M*(C*q^n) < (a*t)^n := by
    rw [pow_zero,mul_one,mul_assoc] at small
    exact small.trans_lt (pow_lt_pow_left₀ g2 (hq.trans g1).le hn.ne')
  obtain ⟨ha1,ha2⟩ := th a pa ha
  rw [div_eq_mul_inv] at ha1 ha2
  exact bad (finite_disk_cut pos hK (inv_pos.mpr hK) outer pa ha ha1 ha2
    (by positivity) de u)

theorem disk_criterion (o : Bool) (d r : ℝ) :
    (d:EReal) < compactRate X Y o r ↔ diskRadius (range X) (range Y) d r < 1 := by
  refine ⟨rate_to_disk kx ky hx hy o d r,fun hit => ?_⟩
  have hs : ∀ A ∈ range X, A.PosDef := by rintro _ ⟨i,rfl⟩; exact hx i
  have hr : ∀ B ∈ range Y, B.PosDef := by rintro _ ⟨j,rfl⟩; exact hy j
  obtain ⟨_,_,_,_,lo,all,_⟩ := disk_lower kx ky (range_nonempty X) (range_nonempty Y) hs hr d r
  obtain ⟨t,ht,h1⟩ := exists_between hit
  refine disk_rate kx ky hx hy (lo.trans_lt ht) h1 ?_ o
  by_contra miss
  exact ht.not_ge (all t miss)

theorem one_separator (o : Bool) (d r : ℝ) :
    (d:EReal) < compactRate X Y o r ↔
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ gapAt (range X) (range Y) d r t := by
  refine ⟨fun h => ?_,fun ⟨_,ht,lt,cut⟩ => disk_rate kx ky hx hy ht lt cut o⟩
  have hs : ∀ A ∈ range X, A.PosDef := by rintro _ ⟨i,rfl⟩; exact hx i
  have hr : ∀ B ∈ range Y, B.PosDef := by rintro _ ⟨j,rfl⟩; exact hy j
  obtain ⟨_,_,_,_,lo,all,_⟩ := disk_lower kx ky (range_nonempty X) (range_nonempty Y) hs hr d r
  obtain ⟨t,ht,h1⟩ := exists_between (rate_to_disk kx ky hx hy o d r h)
  refine ⟨t,lo.trans_lt ht,h1,?_⟩
  by_contra miss
  exact ht.not_ge (all t miss)

theorem disk_rate_formula (o : Bool) (r : ℝ) :
    compactRate X Y o r = diskRate (range X) (range Y) r := by
  refine le_antisymm ?_ (iSup_le (fun d => iSup_le fun h =>
    ((disk_criterion kx ky hx hy o d r).mpr h).le))
  by_contra! h
  obtain ⟨d,lo,hi⟩ := EReal.exists_between_coe_real h
  exact lo.not_ge (le_iSup_of_le d
    (le_iSup_of_le (rate_to_disk kx ky hx hy o d r hi) le_rfl))

theorem compact_agree_no_shilov (r : ℝ) :
    compactRate X Y false r = compactRate X Y true r :=
  (disk_rate_formula kx ky hx hy false r).trans
    (disk_rate_formula kx ky hx hy true r).symm

end QuantumSpectral.Interpolation
