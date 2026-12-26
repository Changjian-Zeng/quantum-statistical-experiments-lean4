import SlopeTrace

noncomputable section
namespace FlagSlopes
open Matrix QuantumFlags FlagCriteria
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1350000

variable {I O D : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype D] [DecidableEq D] {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ}
  {A B : Matrix D D ℂ}

theorem post_pure (p : HasPureReturn X Y A B) (k : CommonChannel A B U V) :
    HasPureReturn X Y U V := by
  obtain ⟨J,H,fj,dj,fh,dh,a,b,x,y,hf,r⟩ := p
  have iden : CommonChannel (rayState a x) (rayState b y) (rayState a x) (rayState b y) :=
    channel_reindex (Equiv.refl _) (fun _ _ => rfl) (fun _ _ => rfl)
  exact ⟨J,H,fj,dj,fh,dh,a,b,x,y,hf,channel_comp r (parallel_channels iden k)⟩

theorem post_classical (p : HasClassicalReturn X Y A B) (k : CommonChannel A B U V) :
    HasClassicalReturn X Y U V := by
  obtain ⟨J,fj,dj,a,b,ha,hb,ma,mb,r⟩ := p
  have iden : CommonChannel (labelState a) (labelState b) (labelState a) (labelState b) :=
    channel_reindex (Equiv.refl _) (fun _ _ => rfl) (fun _ _ => rfl)
  exact ⟨J,fj,dj,a,b,ha,hb,ma,mb,channel_comp r (parallel_channels iden k)⟩

abbrev Relation := ∀ (D : Type) [Fintype D] [DecidableEq D], Matrix D D ℂ → Matrix D D ℂ → Prop

/-- The common isometric embedding and output dimension may vary with the tolerance. -/
def Extended (P : Relation) (U V : Matrix O O ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D)
    (W : Matrix D O ℂ) (T : Matrix D D ℂ),
    Wᴴ * W = 1 ∧ T.PosSemidef ∧ T.trace = 1 ∧
    (CFC.abs (T - W * U * Wᴴ)).trace.re / 2 ≤ δ ∧ P D T (W * V * Wᴴ)

theorem extended_iff (P : Relation)
    (post : ∀ (D : Type) [Fintype D] [DecidableEq D] (A B : Matrix D D ℂ)
      (T : Matrix O O ℂ), P D A B → CommonChannel A B T V → P O T V)
    (hu : U.PosSemidef) (tu : U.trace = 1) :
    Extended P U V ↔ Approximate (fun T => P O T V) U := by
  constructor
  · intro g δ hδ
    obtain ⟨D,f,d,W,T,hw,hT,tT,b,p⟩ := g δ hδ
    have ne : Nonempty O := by
      by_contra h
      let _ : IsEmpty O := ⟨fun i => h ⟨i⟩⟩
      simp [Matrix.trace] at tu
    obtain ⟨i₀⟩ := ne
    obtain ⟨R,r,K,h,a,v⟩ := compress_channel W hw i₀ U V
    have tr : T.trace = (W * U * Wᴴ).trace := by rw [trace_mul_cycle,hw,one_mul,tT,tu]
    have b' := (family_distance K h hT (hu.mul_mul_conjTranspose_same W) tr).trans b
    change applyFamily K (W * U * Wᴴ) = U at a
    rw [a] at b'
    exact ⟨applyFamily K T,family_pos K hT,(family_trace K h T).trans tT,b',
      post D _ _ _ p ⟨R,r,K,h,rfl,v⟩⟩
  intro g δ hδ
  obtain ⟨T,hT,tT,b,p⟩ := g δ hδ
  exact ⟨O,inferInstance,inferInstance,1,T,by simp,hT,tT,by simpa using b,by simpa using p⟩

def Pure (X Y : Matrix I I ℂ) : Relation := fun _ _ _ => HasPureReturn X Y
def ClassicalPair (X Y : Matrix I I ℂ) : Relation := fun _ _ _ => HasClassicalReturn X Y

theorem pure_iff (hu : U.PosSemidef) (tu : U.trace = 1) :
    Extended (Pure X Y) U V ↔ Approximate (fun T => HasPureReturn X Y T V) U :=
  extended_iff _ (fun _ _ _ _ _ _ => post_pure) hu tu

theorem classical_iff (hu : U.PosSemidef) (tu : U.trace = 1) :
    Extended (ClassicalPair X Y) U V ↔ Approximate (fun T => HasClassicalReturn X Y T V) U :=
  extended_iff _ (fun _ _ _ _ _ _ => post_classical) hu tu

end FlagSlopes
