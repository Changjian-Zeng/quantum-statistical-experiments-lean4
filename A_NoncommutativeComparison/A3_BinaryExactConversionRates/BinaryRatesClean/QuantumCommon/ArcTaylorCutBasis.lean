import QuantumCommon.ArcTaylorCut

/-! Sparse certificates for shifted-word comparisons.
The certificate is chosen from the two unweighted matrix alphabets.
One closed list of representatives works for every pair of trace weights. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert Module
set_option maxHeartbeats 700000
variable {I J σ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : σ → Sq I} {B : σ → Sq J} {m : ℕ} {L : Fin m → List σ}

def arcTaylorCut_pair (A : σ → Sq I) (B : σ → Sq J) (l : List σ) : Sq I × Sq J :=
  (indexWord A l,indexWord B l)

def ArcTaylorCutClosed (A : σ → Sq I) (B : σ → Sq J) {m : ℕ} (L : Fin m → List σ) : Prop :=
  let W := Submodule.span ℂ (Set.range (fun i => arcTaylorCut_pair A B (L i)))
  (1,1) ∈ W ∧ ∀ e i, arcTaylorCut_pair A B (e :: L i) ∈ W

private def arcTaylorCut_step (A : σ → Sq I) (B : σ → Sq J) (e : σ) :
    Sq I × Sq J →ₗ[ℂ] Sq I × Sq J where
  toFun p := (A e * p.1,B e * p.2)
  map_add' := by intros; simp only [Prod.fst_add,Prod.snd_add,Matrix.mul_add]; rfl
  map_smul' := by intros; simp only [Prod.smul_fst,Prod.smul_snd,Matrix.mul_smul]; rfl

theorem arcTaylorCut_span (hc : ArcTaylorCutClosed A B L) (l : List σ) :
    arcTaylorCut_pair A B l ∈
      Submodule.span ℂ (Set.range (fun i => arcTaylorCut_pair A B (L i))) := by
  let W := Submodule.span ℂ (Set.range (fun i => arcTaylorCut_pair A B (L i)))
  have h (e : σ) : W ≤ W.comap (arcTaylorCut_step A B e) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hc.2 e i
  induction l with
  | nil => exact hc.1
  | cons e l ih => exact h e ih

theorem arcTaylorCut_basis (A : σ → Sq I) (B : σ → Sq J) :
    ∃ m ≤ Fintype.card I ^ 2 + Fintype.card J ^ 2, ∃ L : Fin m → List σ,
      (∀ i, (L i).length ≤ Fintype.card I ^ 2 + Fintype.card J ^ 2) ∧
      LinearIndependent ℂ (fun i => arcTaylorCut_pair A B (L i)) ∧
      ArcTaylorCutClosed A B L := by
  let d := finrank ℂ (Sq I × Sq J)
  have hd : d = Fintype.card I ^ 2 + Fintype.card J ^ 2 := by
    simp [d,Sq,Module.finrank_matrix,sq]
  let w := arcTaylorCut_pair A B
  let s := {v | ∃ l : List σ, l.length ≤ d ∧ w l = v}
  let W := Submodule.span ℂ s
  have hw (l : List σ) : w l ∈ W :=
    arcTaylorCut_linear w (arcTaylorCut_step A B) (fun _ _ => rfl) W
      (fun k hk => Submodule.subset_span ⟨k,hk,rfl⟩) l
  obtain ⟨f,hf,hs,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ s
  change ∀ i, ∃ l : List σ, l.length ≤ d ∧ w l = f i at hf
  choose L hL he using hf
  have e : (fun i => w (L i)) = f := funext he
  rw [← e] at hs hi
  refine ⟨finrank ℂ W,(Submodule.finrank_le _).trans hd.le,L,
    fun i => (hL i).trans hd.le,hi,?_⟩
  change (1,1) ∈ Submodule.span ℂ (Set.range (fun i => w (L i))) ∧
    ∀ a i, w (a :: L i) ∈ Submodule.span ℂ (Set.range (fun i => w (L i)))
  rw [hs]
  exact ⟨hw [],fun a i => hw (a :: L i)⟩

private def arcTaylorCut_score (U : Sq I) (V : Sq J) : Sq I × Sq J →ₗ[ℂ] ℂ where
  toFun p := (p.1 * U).trace - (p.2 * V).trace
  map_add' := by
    intro p q
    simp only [Prod.fst_add,Prod.snd_add,Matrix.add_mul,trace_add]
    abel
  map_smul' := by
    intro c p
    simp only [Prod.smul_fst,Prod.smul_snd,Matrix.smul_mul,trace_smul,smul_sub,RingHom.id_apply]

private theorem arcTaylorCut_eq (A : σ → Sq I) (B : σ → Sq J) (U : Sq I) (V : Sq J)
    (l : List σ) : arcTaylorCut_pair A B l ∈ LinearMap.ker (arcTaylorCut_score U V) ↔
      (indexWord A l * U).trace = (indexWord B l * V).trace := by
  rw [LinearMap.mem_ker]
  change (indexWord A l * U).trace - (indexWord B l * V).trace = 0 ↔ _
  exact sub_eq_zero

theorem arcTaylorCut_verify (hc : ArcTaylorCutClosed A B L) (U : Sq I) (V : Sq J)
    (he : ∀ i, (indexWord A (L i) * U).trace = (indexWord B (L i) * V).trace)
    (l : List σ) : (indexWord A l * U).trace = (indexWord B l * V).trace := by
  have h : Submodule.span ℂ (Set.range (fun i => arcTaylorCut_pair A B (L i))) ≤
      LinearMap.ker (arcTaylorCut_score U V) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (arcTaylorCut_eq A B U V (L i)).mpr (he i)
  exact (arcTaylorCut_eq A B U V l).mp (h (arcTaylorCut_span hc l))

end QuantumCommon
