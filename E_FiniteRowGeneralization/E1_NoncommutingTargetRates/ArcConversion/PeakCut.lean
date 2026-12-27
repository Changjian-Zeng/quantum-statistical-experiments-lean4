import PeakUnit
noncomputable section
namespace OrderFamily
open Matrix QuantumCommon QCert BlockDiagMemory Real Filter Topology
open JointGrid CongruentForms SingleSign RegularBridge ArcFamily ExteriorPowers
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1500000
open PacketSystems WindowBridge
variable {L : Type} [Fintype L] {S : System L → System L → Prop} {x y : System L} {a d : ℝ}

structure FullOrder (S : System L → System L → Prop) : Prop extends RowCompare.Law S where
  base : lower ≤ S
  total : ∀ u v, S u v ∨ S v u
  strict : ∃ u v, ¬ S u v

namespace FullOrder

theorem scalar (s : FullOrder S) (ha : 0 < a) (hd : 0 < d)
    (h : S (flat L ha) (flat L hd)) : a ≤ d := by
  by_contra! e
  obtain ⟨u,v,bad⟩ := s.strict
  obtain ⟨b,hb,h₁⟩ := (flat_sandwich u).2
  obtain ⟨k,hk,h₂⟩ := (flat_sandwich v).1
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (b/k) ((one_lt_div hd).mpr e)
  have w : S (flat L (div_pos ha hd)) 1 := by
    apply (s.scale (flat L hd)).mp
    rw [one_mul]
    have g : flat L (div_pos ha hd) * flat L hd = flat L ha := by
      unfold flat
      rw [← scalar_mul L (div_pos ha hd) hd]
      simp only [div_mul_cancel₀ _ hd.ne']
    rwa [g]
  have t := (s.scale (flat L hk)).mpr (RowCompare.order_power s.toLaw w n)
  rw [one_pow,one_mul,← flat_pow] at t
  apply bad
  refine s.trans (s.base _ _ h₁) (s.trans ?_ (s.base _ _ h₂))
  refine s.trans (s.base _ _ (flat_mono hb (mul_pos (pow_pos (div_pos ha hd) n) hk)
    ((div_lt_iff₀ hk).mp hn).le)) ?_
  unfold flat at t ⊢
  rw [scalar_mul L (pow_pos (div_pos ha hd) n) hk]
  exact t

def values (S : System L → System L → Prop) (x : System L) : Set ℝ :=
  {t | ∃ ht : 0 < t, S x (flat L ht)}

def eval (S : System L → System L → Prop) (x : System L) : ℝ := sInf (values S x)

theorem populated (s : FullOrder S) (x : System L) : (values S x).Nonempty := by
  obtain ⟨b,hb,g⟩ := (flat_sandwich x).2
  exact ⟨b,hb,s.base _ _ g⟩

omit [Fintype L] in
theorem upper (_s : FullOrder S) (ha : 0 < a) (h : S x (flat L ha)) : eval S x ≤ a :=
  csInf_le (show BddBelow (values S x) from ⟨0,fun _ hv => hv.choose.le⟩) ⟨ha,h⟩

theorem below (s : FullOrder S) (ha : 0 < a) (h : S (flat L ha) x) : a ≤ eval S x := by
  apply le_csInf (s.populated x)
  rintro t ⟨ht,g⟩
  exact s.scalar ha ht (s.trans h g)

theorem pos (s : FullOrder S) (x : System L) : 0 < eval S x := by
  obtain ⟨a,ha,g⟩ := (flat_sandwich x).1
  exact ha.trans_le (s.below ha (s.base _ _ g))

theorem mono (s : FullOrder S) (h : S x y) : eval S x ≤ eval S y := by
  apply le_csInf (s.populated y)
  rintro t ⟨ht,g⟩
  exact s.upper ht (s.trans h g)

theorem exact_flat (s : FullOrder S) (ha : 0 < a) : eval S (flat L ha) = a :=
  le_antisymm (s.upper ha (s.refl _)) (s.below ha (s.refl _))

theorem high (s : FullOrder S) (ha : 0 < a) (h : eval S x < a) : S x (flat L ha) :=
  (s.total _ _).resolve_right fun g => h.not_ge (s.below ha g)

omit [Fintype L] in
theorem low (s : FullOrder S) (ha : 0 < a) (h : a < eval S x) : S (flat L ha) x :=
  (s.total _ _).resolve_right fun g => h.not_ge (s.upper ha g)

theorem one (s : FullOrder S) : eval S 1 = 1 := by
  rw [← weight_one L]
  exact s.exact_flat one_pos

theorem eval_op (s : FullOrder S) (x y : System L)
    (op : System L → System L → System L) (v : ℝ → ℝ → ℝ)
    (mono_op : ∀ {i j k l}, S i j → S k l → S (op i k) (op j l))
    (continuous : ∀ g h : ℝ → ℝ, Continuous g → Continuous h → Continuous (fun t => v (g t) (h t)))
    (positive : ∀ {a b}, 0 < a → 0 < b → 0 < v a b)
    (scalar_op : ∀ {a b} (ha : 0 < a) (hb : 0 < b),
      flat L (positive ha hb) = op (flat L ha) (flat L hb)) :
    eval S (op x y) = v (eval S x) (eval S y) := by
  have lim (d : ℝ) : Tendsto (fun t : ℝ => v (eval S x + d*t) (eval S y + d*t))
      (𝓝[>] 0) (𝓝 (v (eval S x) (eval S y))) := by
    have a := (continuous (fun t => eval S x+d*t) (fun t => eval S y+d*t) (by fun_prop)
      (by fun_prop)).continuousWithinAt (s := Set.Ioi 0) (x := 0)
    simpa [ContinuousWithinAt] using a
  apply le_antisymm
  · apply ge_of_tendsto (lim 1)
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    have hx : 0 < eval S x + 1*t := by simpa using add_pos (s.pos x) ht
    have hy : 0 < eval S y + 1*t := by simpa using add_pos (s.pos y) ht
    apply s.upper (positive hx hy)
    rw [scalar_op hx hy]
    exact mono_op (s.high hx (by linarith)) (s.high hy (by linarith))
  apply le_of_tendsto (lim (-1))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (s.pos x)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (s.pos y))] with t ht ex ey
  change 0 < t at ht
  change t < eval S x at ex
  change t < eval S y at ey
  have hx : 0 < eval S x + (-1)*t := by linarith
  have hy : 0 < eval S y + (-1)*t := by linarith
  apply s.below (positive hx hy)
  rw [scalar_op hx hy]
  exact mono_op (s.low hx (by linarith)) (s.low hy (by linarith))

theorem add (s : FullOrder S) (x y : System L) : eval S (x+y) = eval S x + eval S y := by
  refine s.eval_op x y (· + ·) (· + ·) ?_ (fun _ _ p q => p.add q)
    (fun p q => add_pos p q) (fun p q => scalar_sum L p q)
  intro i j k l h g
  refine s.trans (s.offset h k) ?_
  rw [add_comm j,add_comm j]
  exact s.offset g _

theorem mul (s : FullOrder S) (x y : System L) : eval S (x*y) = eval S x * eval S y :=
  s.eval_op x y (· * ·) (· * ·) (fun p q => RowCompare.order_product s.toLaw p q)
    (fun _ _ p q => p.mul q) (fun p q => mul_pos p q) (fun p q => scalar_mul L p q)

theorem reverse (s : FullOrder S) (x y : System L) (h : reaches x y) : eval S y ≤ eval S x := by
  apply s.mono
  apply s.base
  revert h
  exact Quotient.inductionOn₂ x y fun _ _ e => beneath_of_exact e

end FullOrder
end OrderFamily
