import SpinPadding

noncomputable section
namespace SpinGrouped
open Module Matrix ContinuousLinearMap BlockDiagMemory QuantumCommon GroupScales SegmentSupport
open scoped InnerProductSpace ComplexOrder MatrixOrder
set_option maxHeartbeats 1100000

variable {n m M N : ℕ} {p q c s κ ε β C k d T z t : ℝ}

def Panel (p q c s κ ε T d z t : ℝ) (m : ℕ)
    (w : Fin M → ℝ) (h : Fin N → ℝ) (P : Fin M → Fin N → ℂ) : Prop :=
  ((∀ i j, P i j = 0) ∧ 0 ≤ z ∧ 0 ≤ t) ∨
  (NeZero M ∧ NeZero N ∧
   ∃ (e f : ℤ → spinSpace m) (R : Fin M → Fin N → ℝ)
     (D : Type) (_ : Fintype D) (μ : D → ℝ),
     Matches p z ⌊ε*d⌋₊ w e ∧ Matches q t ⌊ε*d⌋₊ h f ∧
     (∀ l, 0 ≤ μ l) ∧ (∑ l, μ l = 1) ∧
     Nonempty (∀ i j, RatioGrid.Cell μ R i j d (⌊ε*d⌋₊ : ℝ) ε
        (κ*d*Real.sqrt (T^(-(2:ℝ)/3)+(i.val+(j.val:ℝ))/T))) ∧
     let u := weighted ⌊ε*d⌋₊ (vector (1 : Spin m) ∘ e)
     let v := weighted ⌊ε*d⌋₊ (vector (spinTurn c s m) ∘ f)
     (∀ (i : Fin M) (j : Fin N), ⟪u i,v j⟫_ℂ ≠ 0) ∧
     (∀ i j, P i j / ⟪u i,v j⟫_ℂ = (R i j : ℂ)))

def slack (T d β C k : ℝ) := C * (T+1)^k * Real.exp (-β*d)

theorem slack_le (hn : 1 ≤ T) (hc : 0 < κ) (he : 0 < ε) (hb : 0 < β) (hC : 0 ≤ C)
    (hd : scaleStart κ ε β C k 0 * Real.log (T+1) ≤ d) : slack T d β C k ≤ 1 := by
  simpa [slack] using (scale_absorption hn hc he hb hC le_rfl hd).2.1

theorem Panel.realizes {w : Fin M → ℝ} {h : Fin N → ℝ} {P : Fin M → Fin N → ℂ}
    (g : Panel p q c s κ ε T d z t m w h P)
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hu : c^2+s^2=1) (hn : 1 ≤ T) (hc : 0 < κ) (he : 0 < ε) (hb : 0 < β) (hC : 0 ≤ C)
    (hd : scaleStart κ ε β C k 0 * Real.log (T+1) ≤ d)
    (lw : ∀ i, 0 ≤ w i) (lh : ∀ j, 0 ≤ h j) :
    Realizes w h P (width κ ε T d) (1-slack T d β C k)
      (allocation p z (1 : Spin m)) (allocation q t (spinTurn c s m)) := by
  have e₀ : (1 : Spin m)ᴴ * 1 = 1 := by simp
  rcases g with ⟨g,z0,t0⟩|⟨m0,n0,e,f,R,D,inst,μ,l,r,hw,mass,⟨grid⟩,nz,quo⟩
  · rw [show P = fun _ _ => 0 from funext fun i => funext (g i)]
    exact zero_response (sub_nonneg.mpr (slack_le hn hc he hb hC hd))
      (smul_nonneg (Complex.zero_le_real.mpr z0) (coordinates_state (density_state hp hp' e₀)).1)
      (smul_nonneg (Complex.zero_le_real.mpr t0)
        (coordinates_state (density_state hq hq' (spin_turn_unit m hu))).1)
  obtain ⟨sa,bl⟩ := l.bounds hp hp' e₀
  obtain ⟨sb,br⟩ := r.bounds hq hq' (spin_turn_unit m hu)
  exact grid_response hn hc he hb hC le_rfl hd sa sb hw mass grid nz quo lw lh bl br

theorem allocation_sum {B : Type} [Fintype B] (p : ℝ) (z : B → ℝ) (A : Spin m) :
    ∑ b, allocation p (z b) A = allocation p (∑ b, z b) A := by
  unfold allocation
  rw [← Finset.sum_smul,Complex.ofReal_sum]

abbrev Columns {B : Type} (M : B → ℕ) (I : B → Type) (b : B) := Fin (M b) ⊕ I b

variable {B : Type} [Fintype B] [DecidableEq B] {I J : B → Type}
  [∀ b, Fintype (I b)] [∀ b, Fintype (J b)]
  {L H : B → ℕ} {P : ∀ b, Fin (L b) → Fin (H b) → ℂ}

def component (I J : B → Type) (P : ∀ b, Fin (L b) → Fin (H b) → ℂ) :
    (Σ b, Columns L I b) → (Σ b, Columns H J b) → ℂ :=
  entries (I := Columns L I) (J := Columns H J) (fun b => padded (I b) (J b) (P b))

theorem rectangles {z t : B → ℝ} {w : (Σ b, Columns L I b) → ℝ}
    {h : (Σ b, Columns H J b) → ℝ}
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hu : c^2+s^2=1) (hn : 1 ≤ T) (hc : 0 < κ) (he : 0 < ε) (hb : 0 < β) (hC : 0 ≤ C)
    (hd : scaleStart κ ε β C k 0 * Real.log (T+1) ≤ d)
    (lw : ∀ i, 0 ≤ w i) (lh : ∀ j, 0 ≤ h j)
    (g : ∀ b, Panel p q c s κ ε T d (z b) (t b) m
       (fun i => w ⟨b,.inl i⟩) (fun j => h ⟨b,.inl j⟩) (P b)) :
    Realizes w h (component I J P) (width κ ε T d) (1-slack T d β C k)
      (allocation p (∑ b, z b) (1 : Spin m)) (allocation q (∑ b, t b) (spinTurn c s m)) := by
  rw [← allocation_sum,← allocation_sum]
  apply block_response
  intro b
  apply pad_response (sub_nonneg.mpr (slack_le hn hc he hb hC hd))
  exact (g b).realizes hp hp' hq hq' hu hn hc he hb hC hd
    (fun i => lw ⟨b,.inl i⟩) (fun j => lh ⟨b,.inl j⟩)

end SpinGrouped
