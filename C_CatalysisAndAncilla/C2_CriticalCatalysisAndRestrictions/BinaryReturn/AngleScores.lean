import OrderedScores
import FlagAngles

noncomputable section
namespace FlagOrder
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1500000

structure Point where
  u : Bool → ℂ
  v : Bool → ℂ
  ratio : ℝ
  pos : 0 < ratio
  left : rayInner u u = 1
  right : rayInner v v = 1
  common : rayInner u v ≠ 0

structure Trial (I O : Type) [Fintype I] [DecidableEq I] [Fintype O] where
  start : Point
  R : Type
  [fin : Fintype R]
  dest : R → Point
  K : R → Matrix (Bool × O) (I × Bool) ℂ
  tp : ∑ r, (K r)ᴴ * K r = 1

attribute [instance] Trial.fin

abbrev Both (O : Type) := (Point → ℝ) → Matrix (Bool × O) (Bool × O) ℂ
abbrev Values (O : Type) := Both O × Both O

variable {I O J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype J] {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ}

def changeRow (w : Point → ℝ) (u : Point → Bool → ℂ) (X : Matrix I I ℂ)
    (U : Matrix O O ℂ) (t : Trial I O) : Both O := fun g =>
  w t.start • ((∑ r, g (t.dest r) • (t.K r * input X u t.start * (t.K r)ᴴ)) -
    g t.start • output U u t.start)

def test (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) (t : Trial I O) : Values O :=
  (changeRow (fun _ => 1) Point.u X U t,changeRow Point.ratio Point.v Y V t)

def Pass (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) : Prop :=
  ∀ Q : Set (Values O), Complete Q → ∃ t : Trial I O, test X Y U V t ∉ Q

variable {w : Point → ℝ} {u : Point → Bool → ℂ}

def Balance (w : Point → ℝ) (u : Point → Bool → ℂ) (X : Matrix I I ℂ)
    (U : Matrix O O ℂ) (p : J → Trial I O) (a : J → ℝ) : Prop :=
  ∀ g : Point → ℝ,
    ∑ i, (a i*w (p i).start) • (∑ r, g ((p i).dest r) •
      ((p i).K r * input X u (p i).start * ((p i).K r)ᴴ)) =
      ∑ i, g (p i).start • ((a i*w (p i).start) • output U u (p i).start)

omit [DecidableEq O] in
theorem row_iff (p : J → Trial I O) (a : J → ℝ) :
    ∑ j, a j • changeRow w u X U (p j) = 0 ↔ Balance w u X U p a := by
  rw [funext_iff]
  unfold Balance
  apply forall_congr'
  intro g
  simp only [Finset.sum_apply,Pi.smul_apply,changeRow,Pi.zero_apply,smul_smul,smul_sub,
    Finset.sum_sub_distrib,sub_eq_zero,mul_comm (g _),mul_assoc]

omit [DecidableEq O] in
theorem both_iff (p : J → Trial I O) (a : J → ℝ) :
    ∑ j, a j • test X Y U V (p j) = 0 ↔
    Balance (fun _ => 1) Point.u X U p a ∧ Balance Point.ratio Point.v Y V p a := by
  rw [← row_iff,← row_iff,Prod.ext_iff]
  simp [test,Prod.fst_sum,Prod.snd_sum]

def TablePoint (p : Table X Y U V) (j : p.J) : Point :=
  ⟨p.u j,p.v j,p.b j / p.a j,div_pos (p.hb j) (p.ha j),p.unitL j,p.unitR j,p.nz j⟩

def trial (p : Table X Y U V) (j : p.J) : Trial I O where
  start := TablePoint p j
  R := p.J × p.R
  dest := fun kr => TablePoint p kr.1
  K := fun kr => p.K j kr.1 kr.2
  tp := by rw [Fintype.sum_prod_type];exact p.left.tp j

omit [DecidableEq O] in
theorem balance_of_table {D : Matrix I I ℂ} {T : Matrix O O ℂ} (p : Table X Y U V)
    (act : ∀ k, ∑ j, (p.a j * w (TablePoint p j)) •
      applyFamily (p.K j k) (input D u (TablePoint p j)) =
      (p.a k * w (TablePoint p k)) • output T u (TablePoint p k)) :
    Balance w u D T (trial p) p.a := by
  intro g
  change ∑ j, (p.a j * w (TablePoint p j)) • (∑ kr : p.J × p.R, g (TablePoint p kr.1) •
    (p.K j kr.1 kr.2 * input D u (TablePoint p j) * (p.K j kr.1 kr.2)ᴴ)) =
    ∑ k, g (TablePoint p k) • (p.a k * w (TablePoint p k)) • output T u (TablePoint p k)
  simp only [Fintype.sum_prod_type,Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  have a := congrArg (fun M => g (TablePoint p k) • M) (act k)
  simpa only [applyFamily,Finset.smul_sum,smul_comm (g _)] using a

omit [DecidableEq O] in
theorem necessary (p : Table X Y U V) : Pass X Y U V := by
  apply (alternative _).mp
  have hn : Nonempty p.J := by
    by_contra! e
    simpa using p.ma
  refine ⟨p.J,p.finite,hn,trial p,p.a,p.ha,(both_iff _ _).mpr ⟨?_,?_⟩⟩
  · apply balance_of_table
    intro k
    simp only [mul_one]
    exact p.left.act k
  apply balance_of_table
  intro k
  have e (j) : p.a j * (TablePoint p j).ratio = p.b j := mul_div_cancel₀ _ (p.ha j).ne'
  simp only [e]
  exact p.right.act k

end FlagOrder