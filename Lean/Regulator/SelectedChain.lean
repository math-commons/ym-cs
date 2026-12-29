import SelectedFeed
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

variable {η D₀ : ℝ} (P : Background l M) (U : Joint l M)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
  (Y : Displacement l M)


variable (G : Dens (fine l M))

namespace Assembly
variable {c : ℝ} (L : Lift l M)

variable {θ : ℝ} (H : Form (bare l M τ (normalizedAction β A) 1 1))
  (old : Solved τ (fine l M) β C A)

variable {J : (AngleSlot (fine l M) → ℝ) → ℂ}
    (s : 0 < ρ) (e : ρ ≤ 1)

variable (p : 0 < σ) (u₀ : 64*σ ≤ 1)

namespace Moving
variable (i j k : Slot l M)

variable {m Λ D₁ q J₀ : ℝ}

open Conversion YMCS.Ward MeasureTheory YMCS.Vertices
namespace Sequence
variable {m₁ H₁ : ℝ} {s₁ s₂ : Scale l m₁ H₁} {A₀ : Frame.Chart} {N : ℕ} {a : ℝ} (ha : 0 < a)
open Smoothing.MatrixData Criterion VacuumDensity Inputs

open Retained


variable {L₀ : ℝ}

def EdgeOK (s₁ s₂ : Scale l m₁ H₁) (A₀ : Frame.Chart) (τ : ℝ) (h : 0 < r)
    (D K R D₀ δ J₀ ρ t m Λ D₁ E q L₀ : ℝ) (v w : Level) :=
  ∃ S W, Coupled s₁ s₂ A₀ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q v w S W ∧ Powers.Local l s₁.r L₀ S

def Guided (s₁ s₂ : Scale l m₁ H₁) (A₀ : Frame.Chart) (τ : ℝ) (h : 0 < r)
    (D K R D₀ δ J₀ ρ t m Λ D₁ E q L₀ : ℝ) :=
  ∀ (n : ℕ) (M : Shape) (β : ℝ), 0 < β →
    ∃ (C : Schur.Cov M) (A : Field M → ℝ) (G : Dens M) (y : ℕ → Level),
    Prefix l τ h s₁.disk.data.pos D K R D₀ δ J₀ ρ t n y ∧ y n = ⟨M,β,C,A,G⟩ ∧
      ∀ i < n, EdgeOK s₁ s₂ A₀ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q L₀ (y i) (y (i+1))

theorem guidance (ht : 0 < τ) (hl : 2 ≤ l.val) (hb : 0 < b) (fit : Fits R D₀ δ σ ρ)
    (inv : Inverses l τ r D) (j : ResponseAt l τ h D K R D₀ δ ρ ((ρ*σ)*b))
    (u : TransitionAt l τ h s₁.disk.data.pos D K R D₀ δ J₀ ρ ((ρ*σ)*b))
    (run : Runs l τ h s₁.disk.data.pos D K R D₀ δ J₀ ρ ((ρ*σ)*b))
    (pick : Selected l τ h D R D₀ δ b s₁.r L₀)
    (push : Pushes s₁ s₂ A₀ τ h D K R D₀ δ J₀ ρ ((ρ*σ)*b) m Λ D₁ E q L₀) :
    Guided s₁ s₂ A₀ τ h D K R D₀ δ J₀ ρ ((ρ*σ)*b) m Λ D₁ E q L₀ := by
  intro n
  induction n with
  | zero =>
    intro M β p
    obtain ⟨C,A,G,path⟩ := run 0 M β p
    obtain ⟨y,v,e⟩ := index h s₁.disk.data.pos path
    exact ⟨C,A,G,y,v,e,by intro i j; omega⟩
  | succ n ih =>
    intro M β hp
    have pos : 0 < (l.val:ℝ) := by exact_mod_cast l.2
    obtain ⟨C,A,G,w,⟨a,d,c⟩,e,k⟩ := ih (fine l M) (β*l.val) (by positivity)
    have past := d n le_rfl
    rw [e] at past
    change Route l τ h s₁.disk.data.pos D K R D₀ δ J₀ ρ ((ρ*σ)*b) n (fine l M) (β*l.val) C A G at past
    obtain ⟨old,carry⟩ := Route.ends h s₁.disk.data.pos past
    obtain ⟨B,ok,_⟩ := next_solution old ht hl
    obtain ⟨V,v,y⟩ := select_next B h G s₁.disk.data.pos old hb fit inv j u carry
      (pick (Inputs.reached h s₁.disk.data.pos past) B)
    have step := underlying B h G s₁.disk.data.pos y
    have live := push old carry B y
    let Z : Level := ⟨M,(β*l.val)/l.val,Schur.step l M τ C,B.output,V⟩
    let f := fun i => if i ≤ n then w i else Z
    have t₁ (i) (h : i ≤ n) : f i = w i := if_pos h
    have t₂ : f (n+1) = Z := if_neg (by omega)
    refine ⟨Schur.step l M τ C,B.output,V,f,⟨by rw [t₁ 0 (by omega)]; exact a,?_,?_⟩,?_,?_⟩
    · intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl|u
      · rw [t₂]
        exact .next past B step ok v
      · rw [t₁ _ (by omega)]
        exact d i (by omega)
    · intro i hi
      rw [t₁ _ (by omega)]
      by_cases l : i = n
      · subst i
        rw [t₂,e]
        exact .integrate B step
      · rw [t₁ _ (by omega)]
        exact c i (by omega)
    · rw [t₂]
      unfold Z
      rw [mul_div_cancel_right₀ _ pos.ne']
    · intro i hi
      rw [t₁ _ (by omega)]
      by_cases l : i = n
      · subst i
        rw [t₂,e]
        exact live
      · rw [t₁ _ (by omega)]
        exact k i (by omega)

end Sequence
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
