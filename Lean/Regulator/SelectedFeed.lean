import SelectedLift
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

open Conversion
open YMCS.Vertices
variable {κ : ℝ} {m₁ H₁ : ℝ} (s₁ s₂ : Scale l m₁ H₁) (A₀ : Frame.Chart)
  (A₁ : Setup l r s₁)
  (eq : s₂.r = s₁.r)
  (rm : Room A₁ D R E Λ q t (scaleHigh s₂))
  (u₁ : scaleHigh s₂ ≤ κ*t)


namespace Sequence
def Pushes (s₁ s₂ : Scale l m₁ H₁) (A₀ : Frame.Chart) (τ : ℝ) (h : 0 < r)
    (D K R D₀ δ J₀ ρ t m Λ D₁ E q L₀ : ℝ) :=
  ∀ {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ}
    {G : Dens (fine l M)} {out : Dens M}, Solved τ (fine l M) β C A → Carries h K ρ t β A G →
  ∀ (B : Branch l M β τ A),
    ExactLift L₀ B h s₁.disk.data.pos D K R D₀ δ J₀ ρ t G out →
    ∃ S W, Coupled s₁ s₂ A₀ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q
      ⟨fine l M,β,C,A,G⟩ ⟨M,β/l.val,Schur.step l M τ C,B.output,out⟩ S W ∧
      Powers.Local l s₁.r L₀ S

include eq rm u₁ in
theorem selected_feed {L₀ : ℝ} (hl : 2 ≤ l.val) (fits : Fits R D₀ δ σ ρ) (lt : t ≤ ρ)
    (ds : Disk t J₀) (ch : Chosen l τ h D K R D₀ ρ m Λ D₁ E q)
    (su : Allows A₀ l r D D₀ R E J₀ Λ q κ ρ) :
    Pushes s₁ s₂ A₀ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q L₀ := by
  intro M β C A G out old b B y
  have v : EveryStep l τ h D K R D₀ δ ρ t m Λ D₁ E q := every h hl ch fits ds.tiny lt
  have underlyingStep := underlying B h G s₁.disk.data.pos y
  obtain ⟨H,P,L,η,X,Z,tag,w,a,cap,f,lo,u,j,c,o,z⟩ := y
  have ce := v old b B H P L η X Z w a cap f lo u j
  obtain ⟨S,W,o₁,o₂,o₃,o₄,_,T,U,it,ou,y₁,_,fx⟩ := o
  obtain ⟨_,_,_,s,e,sm,_⟩ := fits
  have ci := classical_slice B h P G L H old e X cap ch.ready sm hl b Z u lo
  obtain ⟨V,_,pv,all⟩ := supplied B h _ _ H A₀ lt a T U it ds X W _ ch ce su fx ci
  have d := all (scaleHigh s₂) (positive_high s₂).le u₁
  have germ := d.prepared.lift_germ _ G U ci.shift ou (adjusted_box h P L s e cap sm) lo ce.point
  refine ⟨S,W,.of_step B old underlyingStep H P L η X S W T U V
    ⟨cap,lo,z,ce,o₁,o₂,o₃,o₄,y₁,pv,germ,?_⟩,.rows S (tag S o₂ o₁)⟩
  intro k
  obtain ⟨G₁,g⟩ := d.rows H e lt k A₁ rm ce.point cap.positive
  exact ⟨G₁,g,fun _ n I a => g.interact eq I n a germ rfl⟩
end Sequence
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
