import SaddleWindows
import SpinLines

noncomputable section
namespace SpinLattice
open Real AngleContact ArcDifferential SaddleResponse Set Filter Topology Metric
set_option maxHeartbeats 1850000

def displacement (z τ x : ℝ) := -((1-2*z)*x)+τ
def tangentVector (c s r z τ : ℝ) : Coord :=
  (-(1-2*z),displacement z τ (X r),displacement z τ (Y c s r))

def family (c s : ℝ) (R : Set ℝ) (D : Set Coord) : Set Parameters :=
  (fun x : ℝ × Coord × Coord × Coord => ((c,s,x.1,0),x.2)) '' (R ×ˢ D ×ˢ D ×ˢ D)

theorem family_compact {c s : ℝ} {R : Set ℝ} {D : Set Coord} (hr : IsCompact R) (hd : IsCompact D) :
    IsCompact (family c s R D) := (hr.prod (hd.prod (hd.prod hd))).image (by fun_prop)

theorem family_mem {c s r : ℝ} {R : Set ℝ} {D : Set Coord} {u v w : Coord}
    (hr : r ∈ R) (hu : u ∈ D) (hv : v ∈ D) (hw : w ∈ D) :
    ((c,s,r,0),u,v,w) ∈ family c s R D :=
  ⟨(r,u,v,w),⟨hr,hu,hv,hw⟩,rfl⟩

variable {c s r z τ δ ν : ℝ}

theorem forward_tangent (e : Interior c s r) (τpos : 0 < τ) (z : ℝ) :
    ArcDifferential.slope c s r (tangentVector c s r z τ) < 0 := by
  rw [ArcDifferential.slope,AngleDirectional.coefficient_eq e]
  simp only [tangentVector,displacement]
  linarith only [τpos,mul_pos (B_pos e) τpos]

theorem local_direction (e : Interior c s r) (τpos : 0 < τ) (z : ℝ) :
    ∃ δ > 0, (∀ R ∈ closedBall r δ, Interior c s R) ∧
      ∀ R ∈ closedBall r δ, ∀ v ∈ closedBall (tangentVector c s r z τ) δ, ArcDifferential.slope c s R v < 0 := by
  let u := tangentVector c s r z τ
  have m : ContinuousAt (fun p : ℝ × Coord => ArcDifferential.slope c s p.1 p.2) (r,u) := by
    unfold ArcDifferential.slope AngleDirectional.coefficient alpha beta
    fun_prop (disch := first | exact e.plus.ne' | exact e.minus.ne')
  have h₁ : ∀ᶠ p : ℝ × Coord in 𝓝 (r,u), 0 < p.1 :=
    continuousAt_fst.eventually (lt_mem_nhds e.radius)
  have h₂ : ∀ᶠ p : ℝ × Coord in 𝓝 (r,u), c*p.1 < s :=
    (continuousAt_fst.const_mul c).eventually (gt_mem_nhds e.inside)
  obtain ⟨a,ha,h⟩ := Metric.eventually_nhds_iff.mp
    (h₁.and (h₂.and (m.eventually (gt_mem_nhds (forward_tangent e τpos z)))))
  refine ⟨a/2,half_pos ha,?_,?_⟩
  · intro R hr
    have i := h (y := (R,u)) (by
      rw [Prod.dist_eq,dist_self,max_lt_iff]
      exact ⟨(mem_closedBall.mp hr).trans_lt (half_lt_self ha),ha⟩)
    exact ⟨e.left,e.right,e.unit,i.1,i.2.1⟩
  intro R hr v hv
  have i := h (y := (R,v)) (by
    rw [Prod.dist_eq,max_lt_iff]
    exact ⟨(mem_closedBall.mp hr).trans_lt (half_lt_self ha),
      (mem_closedBall.mp hv).trans_lt (half_lt_self ha)⟩)
  exact i.2.2

def Directed (K T : Set Parameters) (c s r z τ δ : ℝ) : Prop :=
  ∀ {I : Type} {u v : I → ℝ} {R H k d w : ℝ},
    |R-r| ≤ δ → |(k-H)/d - (-(1-2*z))| ≤ δ →
    (∀ i, |u i/d-displacement z τ (X r)| ≤ δ) →
    (∀ i, |v i/d-displacement z τ (Y c s r)| ≤ δ) →
    (∀ i j, |(u i-u j)/w| ≤ 2) → (∀ i j, |(v i-v j)/w| ≤ 2) →
    Triples K T c s R H k d w u v

theorem directions (e : Interior c s r) (τpos : 0 < τ) (z : ℝ) {ν : ℝ} (nu : 0 < ν) :
    ∃ K T δ η, 0 < δ ∧ 0 < η ∧ Coverage K T ν η ∧ Directed K T c s r z τ δ := by
  obtain ⟨δ,hd,inside,strict⟩ := local_direction e τpos z
  let R := closedBall r δ
  let D := closedBall (tangentVector c s r z τ) δ ∪ ({ei,ej} : Set Coord)
  let A := closedBall (0:Coord) 2
  let K := family c s R D
  let T := family c s R A
  have hR : IsCompact R := isCompact_closedBall _ _
  have hD : IsCompact D := (isCompact_closedBall _ _).union (by simp)
  have hA : IsCompact A := isCompact_closedBall _ _
  have region (V : Set Coord) : ∀ v ∈ family c s R V, Interior v.1.1 v.1.2.1 v.1.2.2.1 := by
    rintro _ ⟨x,hx,rfl⟩
    exact inside _ hx.1
  have forwardD {t : ℝ} (ht : t ∈ R) {v : Coord} (hv : v ∈ D) : ArcDifferential.slope c s t v < 0 := by
    have g := inside t ht
    rcases hv with hv|hv
    · exact strict t ht v hv
    rcases Set.mem_insert_iff.mp hv with rfl|hv
    · norm_num [ArcDifferential.slope,ei,AngleDirectional.coefficient_eq g]
    rw [Set.mem_singleton_iff.mp hv]
    simpa [ArcDifferential.slope,ej,AngleDirectional.coefficient_eq g] using B_pos g
  have sign : ∀ v ∈ K, forward v := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨forwardD hx.1 hx.2.1,forwardD hx.1 hx.2.2.1,forwardD hx.1 hx.2.2.2⟩
  obtain ⟨η,hη,hc⟩ := coverage (family_compact hR hD) (family_compact hR hA)
    (region D) (region A) sign nu
  refine ⟨K,T,δ,η,hd,hη,hc,?_⟩
  intro I u v t H k d w ht h₀ h₁ h₂ h₃ h₄
  have tr : t ∈ R := by rwa [show R=closedBall r δ from rfl,mem_closedBall,Real.dist_eq]
  constructor
  · intro i
    have m : direction H k u v i d ∈ D := by
      apply Set.mem_union_left
      simp only [mem_closedBall,Prod.dist_eq,direction,tangentVector,Real.dist_eq,max_le_iff]
      exact ⟨h₀,h₁ i,h₂ i⟩
    have p : ei ∈ D := Or.inr (by simp)
    have q : ej ∈ D := Or.inr (by simp)
    exact ⟨family_mem tr m p q,family_mem tr p m q,family_mem tr q m p,family_mem tr p q m⟩
  intro i j
  have m : crossDir u v i j w ∈ A := by
    simp only [A,mem_closedBall,dist_zero_right,crossDir,Prod.norm_def,norm_zero,
      Real.norm_eq_abs,max_le_iff]
    exact ⟨by norm_num,h₃ i j,h₄ i j⟩
  have p : ei ∈ A := by norm_num [ei,A,Prod.norm_def]
  have q : ej ∈ A := by norm_num [ej,A,Prod.norm_def]
  exact ⟨family_mem tr p m q,family_mem tr q m p⟩

variable {K T : Set Parameters} {h k M N w n m : ℕ} {d : ℝ}

theorem Bounds.cross (e : Bounds h k M w) (hw : 0 < w) (a b : Pair w) :
    |(e.line.move a-e.line.move b)/(w:ℝ)| ≤ 2 := by
  have tw : 0 < (w:ℝ) := by exact_mod_cast hw
  rw [abs_div,abs_of_pos tw,div_le_iff₀ tw]
  obtain ⟨l,r⟩ := abs_lt.mp (e.move_band a)
  obtain ⟨v,t⟩ := abs_lt.mp (e.move_band b)
  exact abs_le.mpr (by constructor <;> linarith only [l,r,v,t])

theorem Bounds.move_direction (e : Bounds h k M w) (hd : 0 < d)
    (width : (w:ℝ)+1 ≤ δ*d) {x : ℝ} (he : (e.stop:ℤ)-e.start = ⌊d*x⌋) (a : Pair w) :
    |e.line.move a/d-x| ≤ δ := by
  rw [show e.line.move a/d-x = (e.line.move a-d*x)/d by field_simp,
    abs_div,abs_of_pos hd,div_le_iff₀ hd]
  exact (e.rounded_move he a).le.trans width

theorem Directed.of_bounds (g : Directed K T c s r z τ δ)
    (e : Bounds h k M w) (f : Bounds h k N w) {R : ℝ}
    (hr : |R-r| ≤ δ) (height : |((k:ℝ)-h)/d - (-(1-2*z))| ≤ δ)
    (hd : 0 < d) (hw : 0 < w) (width : (w:ℝ)+1 ≤ δ*d)
    (row : (e.stop:ℤ)-e.start = ⌊d*(-((1-2*z)*X r)+τ)⌋)
    (col : (f.stop:ℤ)-f.start = ⌊d*(-((1-2*z)*Y c s r)+τ)⌋) :
    Triples K T c s R h k d w (fun i : Draw w => e.line.move i.1)
      (fun i : Draw w => f.line.move i.2) :=
  g hr height (fun i => e.move_direction hd width row i.1)
    (fun i => f.move_direction hd width col i.2)
    (fun i j => e.cross hw i.1 j.1) (fun i j => f.cross hw i.2 j.2)

theorem rounded_height (b : Fin (n/2+1)) (a : Fin (m/2+1))
    (hn : 0 < n) (hd : 0 < d) (diff : d = (n:ℝ)-m)
    (target : a.val = ⌊(m:ℝ)*((b.val:ℝ)/n)⌋₊)
    (near : 2*d*|(b.val:ℝ)/n-z|+2 ≤ δ*d) :
    |(((m-2*a.val:ℕ):ℝ)-((n-2*b.val:ℕ):ℝ))/d - (-(1-2*z))| ≤ δ := by
  have n₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  have l : (a.val:ℝ) ≤ (m:ℝ)*((b.val:ℝ)/n) := by
    rw [target]
    exact Nat.floor_le (by positivity)
  have u : (m:ℝ)*((b.val:ℝ)/n) < (a.val:ℝ)+1 := by
    rw [target]
    exact Nat.lt_floor_add_one _
  have p : d*((b.val:ℝ)/n) = b.val - m*((b.val:ℝ)/n) := by
    rw [diff,sub_mul,mul_div_cancel₀ _ n₀.ne']
  have q := mul_le_mul_of_nonneg_left (le_abs_self ((b.val:ℝ)/n-z)) hd.le
  have j := mul_le_mul_of_nonneg_left (neg_le_abs ((b.val:ℝ)/n-z)) hd.le
  rw [Nat.cast_sub (by omega : 2*a.val ≤ m),Nat.cast_sub (by omega : 2*b.val ≤ n)]
  push_cast
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hd]
    linarith only [p,diff,l,near,j]
  rw [sub_le_iff_le_add,div_le_iff₀ hd]
  linarith only [p,diff,u,near,q]

end SpinLattice

