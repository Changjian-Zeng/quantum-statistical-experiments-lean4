import NestRateRead

noncomputable section
namespace NestOrder
open scoped ENNReal
open Set
set_option maxHeartbeats 1400000
variable {M : Type*} [AddCommMonoid M]

variable {P : Law M} {x y u : M}

def normalized (P : Law M) (u : M) : Set (M → ℝ) :=
  {k | k u = 1 ∧ (∀ a, 0 ≤ k a) ∧ (∀ a b, k (a+b) = k a + k b) ∧
    (∀ a b, P a b → k b ≤ k a)}

abbrev Panel (P : Law M) (u : M) := ↥(normalized P u)

theorem read_many {k : M → ℝ} (h : k ∈ normalized P u) (a : M) (n : ℕ) :
    k (n • a) = n * k a := by
  induction n with
  | zero =>
    have e := h.2.2.1 0 0
    rw [add_zero] at e
    simp only [zero_smul,Nat.cast_zero,zero_mul]
    linarith
  | succ n ih => rw [succ_nsmul,h.2.2.1,ih,Nat.cast_succ,add_mul,one_mul]

theorem compact_panel (b : ∀ x, ∃ n : ℕ, P (n•u) x) : CompactSpace (Panel P u) := by
  choose N h using b
  have m : IsCompact (Set.Icc (0:M → ℝ) (fun a => (N a:ℝ))) := isCompact_Icc
  have c : IsClosed (normalized P u) := by
    unfold normalized
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_eq (continuous_apply _) continuous_const).inter
      ((isClosed_iInter (fun a => isClosed_le continuous_const (continuous_apply _))).inter
        (IsClosed.inter ?_ ?_))
    · refine isClosed_iInter fun a => isClosed_iInter fun d => ?_
      exact isClosed_eq (continuous_apply (a+d)) (show Continuous (fun k : M → ℝ => k a + k d) by fun_prop)
    exact isClosed_iInter (fun a => isClosed_iInter (fun d => isClosed_iInter
      (fun _ => isClosed_le (continuous_apply _) (continuous_apply _))))
  apply isCompact_iff_compactSpace.mp
  refine m.of_isClosed_subset c ?_
  intro k g
  refine ⟨g.2.1,fun a => ?_⟩
  simpa only [read_many g,g.1,mul_one] using g.2.2.2 _ _ (h a)

theorem separate (o : Order P) (b : ∀ z, ∃ n : ℕ, P (n•u) z) (d : ∀ z, P z 0)
    (h : Avoids P x y) : ∃ k : Panel P u, k.val x ≤ k.val y := by
  obtain ⟨Q,l,w,t,f⟩ := total_order o h
  have v : Basis Q u := by
    refine ⟨w,fun a => l _ _ (d a),fun a => (b a).imp (fun i j => l _ _ j),?_,f⟩
    intro n p r
    obtain ⟨m,g⟩ := b y
    apply t n p
    have e := w.many r m
    rw [smul_zero,smul_smul,mul_comm,← smul_smul] at e
    exact w.trans (l _ _ (d _)) (w.trans e (w.many (l _ _ g) n))
  refine ⟨⟨val Q u,v.one,fun a => le_csSup (v.bdd a) (v.at_zero a),v.sum,
    fun a z e => v.mono (l _ _ e)⟩,v.mono ((f y x).resolve_right ?_)⟩
  simpa only [one_smul] using t 1 one_pos

def stable (P : Law M) : Law M := fun x y => ∃ z, P (x+z) (y+z)

structure Process (P : Law M) : Prop where
  refl : ∀ x, P x x
  trans : ∀ {a b c}, P a b → P b c → P a c
  join : ∀ {x y z t}, P x y → P z t → P (x+z) (y+t)
  drop : ∀ a, P a 0

theorem seed (a : P x y) : stable P x y := ⟨0, by simpa using a⟩

theorem Process.order (p : Process P) : Order (stable P) := by
  refine ⟨fun x => seed (p.refl x),?_,?_⟩
  · rintro a b x y ⟨s,h⟩ ⟨t,g⟩
    refine ⟨s+t,?_⟩
    rw [add_add_add_comm a x,add_add_add_comm b y]
    exact p.join h g
  · rintro a b c ⟨t,g⟩
    exact ⟨c+t,by rwa [← add_assoc,← add_assoc]⟩

theorem Process.separate (p : Process P) (b : ∀ z, ∃ n : ℕ, P (n•u) z)
    (h : Avoids (stable P) x y) : ∃ k : Panel P u, k.val x ≤ k.val y := by
  obtain ⟨k,g⟩ := NestOrder.separate p.order (fun z => (b z).imp (fun i j => seed j))
    (fun z => seed (p.drop z)) h
  exact ⟨⟨k.val,k.property.1,k.property.2.1,k.property.2.2.1,
    fun _ _ e => k.property.2.2.2 _ _ (seed e)⟩,g⟩

end NestOrder
#print axioms NestOrder.normalized
#print axioms NestOrder.Panel
#print axioms NestOrder.read_many
#print axioms NestOrder.compact_panel
#print axioms NestOrder.separate
#print axioms NestOrder.stable
#print axioms NestOrder.Process
#print axioms NestOrder.seed
#print axioms NestOrder.Process.order
#print axioms NestOrder.Process.separate
