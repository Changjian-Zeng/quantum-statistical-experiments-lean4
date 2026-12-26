import Joint
import Obstruction
import Boundary

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
noncomputable section
open Matrix
open scoped Kronecker ComplexOrder ComplexConjugate
namespace QCert
open Filter Set

/-- Amplification acts by the same map on each block. -/
def channel {I J : Type} [Fintype I] [Fintype J] (T : Sq I →ₗ[ℂ] Sq J) : Prop :=
  PTP T ∧ ∀ (k : ℕ) (M : Sq (Fin k × I)), M.PosSemidef →
    (Matrix.of (fun i j : Fin k × J =>
      T (M.submatrix (Prod.mk i.1) (Prod.mk j.1)) i.2 j.2)).PosSemidef

def perfect {I J : Type} [Fintype I] [Fintype J] (A B : Sq I) (C D : Sq J) (n m : ℕ) :=
  ∃ T : Sq (IxPow I n) →ₗ[ℂ] Sq (IxPow J m),
    channel T ∧ T (tpow A n) = tpow C m ∧ T (tpow B n) = tpow D m

def rates34 {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A B : Sq I) (C D : Sq J) : Set ℝ :=
  closure ((fun t => paperD A B t / paperD C D t) '' {t | QRate.regular t})

theorem regular34 {t : ℝ} (ht : QRate.regular t) :
    paperD leftR leftS t / paperD rightR rightS t =
      QRate.quot (renyi leftR leftS) (renyi rightR rightS) t :=
  paper_ratio leftR_valid.1 leftS_valid.1 rightR_valid.1 rightS_valid.1
    (fun _ h _ => reverse_left (by linarith)) (fun s _ _ => reverse_right s) ht

theorem all34 (t : ℝ) (h : 1/2 ≤ t) (hn : t ≠ 1) :
    renyi rightR rightS t ≤ renyi leftR leftS t ∧ 0 < renyi rightR rightS t :=
  ⟨(all_orders (by linarith) hn).1.le,(all_orders (by linarith) hn).2⟩

theorem value34 : 1 ≤ sInf (rates34 leftR leftS rightR rightS) := by
  refine le_csInf ⟨_,subset_closure ⟨2,by norm_num [QRate.regular],rfl⟩⟩ ?_
  have h : rates34 leftR leftS rightR rightS ⊆ Set.Ici 1 := by
    apply closure_minimal _ isClosed_Ici
    rintro _ ⟨t,ht,rfl⟩
    change 1 ≤ paperD leftR leftS t / paperD rightR rightS t
    rw [regular34 ht]
    exact QRate.quot_lower _ _ all34 ht
  exact fun _ hx => h hx

theorem zero_gap :
    limsup (QRate.best (perfect leftR leftS rightR rightS)) atTop ≤ 1/265 ∧
    (1:ℝ)/265 < 1 ∧ 1 ≤ sInf (rates34 leftR leftS rightR rightS) := by
  refine ⟨exact_limit ?_,by norm_num,value34⟩
  rintro _ _ ⟨T,ht,hr,hs⟩
  exact ⟨T,ht.1,hr,hs⟩

/-- A necessary subclaim of universal achievability, restricted to 4-to-2,
    with regular orders closed under limits and with limsup already allowed. -/
def universal34 : Prop :=
  ∀ (A B : Sq (Bit ⊕ Bit)) (C D : Sq Bit),
    (A.PosDef ∧ A.trace = 1) → (B.PosDef ∧ B.trace = 1) →
    (C.PosDef ∧ C.trace = 1) → (D.PosDef ∧ D.trace = 1) →
    A*B ≠ B*A → C*D ≠ D*C →
    sInf (rates34 A B C D) ≤ limsup (QRate.best (perfect A B C D)) atTop

theorem refute34 : ¬ universal34 := by
  intro h
  have e := h _ _ _ _ leftR_valid leftS_valid rightR_valid rightS_valid left_ne right_ne
  exact (not_lt_of_ge e) (zero_gap.1.trans_lt (zero_gap.2.1.trans_le zero_gap.2.2))

def imperfect (δ : ℕ → ℝ) (n m : ℕ) : Prop :=
  ∃ T : Sq (IxPow (Bit ⊕ Bit) n) →ₗ[ℂ] Sq (IxPow Bit m),
    channel T ∧ T (tpow leftS n) = tpow rightS m ∧
    ∃ hw : (T (tpow leftR n)).IsHermitian,
      traceDist (T (tpow leftR n)) (tpow rightR m) hw (tpow_pd rightR_valid.1 m).1 ≤ δ n

theorem exponential_output :
    limsup (QRate.best (imperfect (fun n => Real.exp (-decay*n)))) atTop ≤ 1/128 := by
  apply exp_limit
  rintro _ _ ⟨T,ht,hs,hw,hd⟩
  exact ⟨T,ht.1,hs,hw,hd⟩

end QCert

#print axioms QCert.channel
#print axioms QCert.perfect
#print axioms QCert.rates34
#print axioms QCert.regular34
#print axioms QCert.all34
#print axioms QCert.value34
#print axioms QCert.zero_gap
#print axioms QCert.universal34
#print axioms QCert.refute34
#print axioms QCert.imperfect
#print axioms QCert.exponential_output
