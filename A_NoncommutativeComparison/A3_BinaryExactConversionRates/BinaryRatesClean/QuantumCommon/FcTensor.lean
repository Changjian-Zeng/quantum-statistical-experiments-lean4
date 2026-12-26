import QuantumCommon.FcPowerCost

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Set Filter Topology Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1800000

variable {I G U V : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {Z : Fin 2 → Sq U}
  {p r : Fin 2 → ℝ} {s t : ℝ} {J : Finset (Fin 2)} {n k : ℕ}

omit [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G] in
theorem fcKronecker {A B : Sq I} {C D : Sq G}
    (ha : A.PosSemidef) (hd : D.PosSemidef)
    (hab : LoewnerLE A B) (hcd : LoewnerLE C D) :
    LoewnerLE (A ⊗ₖ C) (B ⊗ₖ D) := by
  have h := (((show (B-A).PosSemidef from hab).kronecker hd).add
      (ha.kronecker (show (D-C).PosSemidef from hcd)))
  have he : (B ⊗ₖ D) - (A ⊗ₖ C) = ((B-A) ⊗ₖ D) + (A ⊗ₖ (D-C)) := by
    ext i j : 1
    change B i.1 j.1 * D i.2 j.2 - A i.1 j.1 * C i.2 j.2 =
      (B i.1 j.1 - A i.1 j.1) * D i.2 j.2 + A i.1 j.1 * (D i.2 j.2 - C i.2 j.2)
    ring
  unfold LoewnerLE
  rw [he]
  exact h

theorem fcFits_kron {W : Fin 2 → Sq V} (hx : ∀ i, IsQuantumState (X i))
    (hw : ∀ i, IsQuantumState (W i)) (h : FcFits X Y p) (g : FcFits Z W r)
    (hp : ∀ i, 0 ≤ p i) :
    FcFits (fun i => X i ⊗ₖ Z i) (fun i => Y i ⊗ₖ W i) (fun i => p i * r i) := by
  obtain ⟨Φ,a⟩ := h
  obtain ⟨Ψ,b⟩ := g
  refine ⟨kronChannel Φ Ψ,fun i => ?_⟩
  have he := fcKronecker ((Φ.apply_posSemidef (hx i).1).smul
    (show (0:ℂ) ≤ (p i : ℂ) by exact_mod_cast hp i)) (hw i).1 (a i) (b i)
  rw [smul_kronecker,kronecker_smul,smul_smul] at he
  rw [kron_apply,Complex.ofReal_mul]
  exact he

theorem fcFits_relabel (h : FcFits X Y p) (e : U ≃ I) (f : V ≃ G) :
    FcFits (fun i => (X i).submatrix e e) (fun i => (Y i).submatrix f f) p := by
  obtain ⟨Φ,hΦ⟩ := h
  refine ⟨relabel e f Φ,fun i => ?_⟩
  rw [relabel_apply]
  exact (show (Y i - (p i : ℂ) • Φ.apply (X i)).PosSemidef from hΦ i).submatrix f

theorem fcAt_add (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    {a b : ℕ} (h : FcAt (fcBlock X n) (fcBlock Y a) J s)
    (g : FcAt (fcBlock X k) (fcBlock Y b) J t) :
    FcAt (fcBlock X (n+k)) (fcBlock Y (a+b)) J (s+t) := by
  have hh := fcFits_kron (fcBlock_state hx n) (fcBlock_state hy b) h.2 g.2
    (fun i => (fcMass_pos J s i).le)
  refine ⟨add_nonneg h.1 g.1,?_⟩
  rw [fcMass_add]
  obtain ⟨Φ,hΦ⟩ := hh
  refine ⟨relabel (splitWord I n k) (splitWord G a b) Φ,fun i => ?_⟩
  unfold fcBlock
  rw [tensor_split,tensor_split (Y i),relabel_apply]
  exact (show ((tensorPowerMat (Y i) a ⊗ₖ tensorPowerMat (Y i) b) -
    ((fcMass J s i * fcMass J t i : ℝ) : ℂ) • Φ.apply
      (tensorPowerMat (X i) n ⊗ₖ tensorPowerMat (X i) k)).PosSemidef from
        hΦ i).submatrix (splitWord G a b)

omit [Fintype I] [DecidableEq I] in
theorem fcOneWord (X : Fin 2 → Sq I) : fcBlock X 1 = fun i =>
    (X i).submatrix (Equiv.funUnique (Fin 1) I) (Equiv.funUnique (Fin 1) I) := by
  funext i
  ext a b : 1
  simp [fcBlock,tensorPowerMat_apply,Equiv.funUnique]

theorem fcAt_unit (h : FcAt X Y J t) : FcAt (fcBlock X 1) (fcBlock Y 1) J t := by
  refine ⟨h.1,?_⟩
  rw [fcOneWord,fcOneWord]
  exact fcFits_relabel h.2 _ _

theorem fcAt_power (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (h : FcAt X Y J t) (n : ℕ) : FcAt (fcBlock X n) (fcBlock Y n) J (n*t) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul,fcZero (fcBlock_state hx 0) (fcBlock_state hy 0)]
    exact exact_empty X Y (fun i => (hx i).2) 0
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    exact fcAt_add hx hy ih (fcAt_unit h)

end QuantumCommon
