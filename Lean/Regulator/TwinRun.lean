import TwinCharge
import TwinBudget
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
namespace RegularCover

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}

open YMCS.SignedCover.TiltDisk
variable {J : Laws M} {J' : Laws N} {s : Rect M N}


variable {P : AngleBox M p.c → ℂ} {U : Field M}

def rootError (d V σ L F : ℝ) :=
  2*exp (-(d/8*F)) + coverCost V (σ/2) F * exp L

def Paid (p : Setup l τ k) (γ D F : ℝ) (n : ℕ) (s : Rect M N) (J' : Laws N) (ε : ℝ) :=
  Agrees p (halfValue p s J') ∧ Integrable (glue p (halfValue p s J')) (prior M) ∧
  ∃ J : Laws M, ReadAt p γ D M F n J ∧ J.a 1 ≠ 0 ∧
    ‖1 - removed l k F n J * rootZ p s J'‖ ≤ ε

set_option maxHeartbeats 600000 in
lemma Backed.recover (h : Backed p γ D d A C F M n J)
    (w : ComplexWindow p γ D σ T)
    (u : Anchor p J (anchoredLog p J)) (v : Anchor p J' (anchoredLog p J'))
    (z : ReadAt p γ D N F n J') (c : Forest.count N = 2*Forest.count M)
    (t : T ≤ a*F) (f : 0 < F) (g : F ≤ exp (σ*(a*F)/2))
    (m : SectionOn p M) (b : WindowSize a V F M)
    (e : |C| * V ≤ σ*a/2) (j : 0 ≤ A)
    (l₀ : coverCost V (σ*a) F ≤ 1/2) (s : Rect M N) :
    Paid p γ D F n s J' (rootError d V (σ*a) (p.base+A*V) F) := by
  have r : SideFloor 1 (a*F) M := by simpa [SideFloor] using b.1
  have i := w _ t _ g s r n h.1 z
  rw [← mul_assoc σ a F] at i
  have q : localCost M (σ*a) F ≤ 1/2 := (local_cap b.2 _).trans l₀
  have a₁ := half_near h.1 u s c i (by unfold localCost at q; linarith)
  have nn : 0 ≤ localCost M (σ*a) F :=
    by have := Forest.count_pos M; unfold localCost; positivity
  obtain ⟨a₂,a₃,o⟩ := root_restore u v z m f nn q a₁ h.2.1 h.2.2.1
  exact ⟨a₂,a₃,J,h.1,u.2.2.1,o.trans (add_le_add le_rfl (paying b.2 f j e _))⟩

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
