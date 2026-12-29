import LevelOrbitContinuity
/-!
# Phase rows on a fixed angular ball yield the charged oscillation estimate
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Schur.Window Schur.Window.Density
open ScoreRows.Propagation.VacuumDensity.Mixed
variable {l : ℕ+} {M : Shape} {r K ε β y h a : ℝ}
open ScoreRows.Propagation.VacuumDensity
variable {δ b t s J η : ℝ} {i : Axis} {o x : Site M} {e : Site M × Axis}
variable {T : OutputSeries M} {u v : Config M} {m : AngleSlot M →₀ ℕ}
variable {ι : Type} {f g : ι → ℂ}
namespace Orbit
open Higher Tent
variable {z z' : Fin 4 → Config M}
variable {U V W Y : Field M} {G : Dens M} {ρ : ℝ} {k n : ℕ}
variable {F : Field M → ℝ} {I : Laws M} {g : Frames M} {q d : ℝ}
structure Size (ρ h d r q : ℝ) : Prop where
  pos : 0 < d
  half : h ≤ ρ/2
  hy : 0 < ρ
  room : Margin r q (3*d)
  dom : Domain (3*d) h
  rad : Radius ρ 0 d

theorem sizes (hy : 0 < ρ) (hh : 0 < h) (low : h ≤ ρ/2) :
    ∃ d r q, Size ρ h d r q := by
  obtain ⟨v,hv,k⟩ := from_link hh
  let d := min v 1/3
  have hd : 0 < d := by unfold d; positivity
  have dd : 3*d ≤ v := by unfold d; linarith only [min_le_left v 1]
  obtain ⟨r,q,g⟩ := margins (show 0 < 3*d by positivity)
  have back : Domain (3*d) h := by
    intro M U u
    have a₀ := k (small_mono u dd)
    exact ⟨a₀.1.le,a₀.2⟩
  refine ⟨d,r,q,hd,low,hy,g,back,hd,?_,?_,?_⟩
  · unfold d
    linarith only [min_le_right v 1]
  · intro M U u
    exact ⟨(back u).1.trans (low.trans (half_le_self hy.le)),(back u).2.1⟩
  intro M u hu
  rw [norm_le_zero_iff.mp hu,lift_zero]
  exact small_one hd

def PhaseRows (I : Laws M) (G : Dens M) (ρ h : ℝ) :=
  ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ u : Space M, ‖u‖ ≤ h → I.a (lift u) ≠ 0 ∧
    (‖I.a (lift u)‖ : ℂ) * Complex.exp (Complex.I * ((chartSum ρ G u).im : ℂ)) =
      c * I.a (lift u)

theorem Size.live (sz : Size ρ h d r q) (ht : 0 < t) (hk : 0 ≤ K)
    (p : pays ht.le K G) (f : PhaseRows I G ρ h) :
    Live I (readAt G ρ (3*d)) (3*d) := by
  obtain ⟨m,c⟩ := readable ht hk sz.hy p sz.dom (by have := sz.pos; positivity) sz.half
  obtain ⟨z,u,e⟩ := f
  refine ⟨⟨m,z,u,?_⟩,?_,c⟩
  · intro V v
    have b₀ := sz.dom v
    have j := (e _ b₀.1).2
    rw [b₀.2.1] at j
    rwa [read_eq _ _ v]
  intro V v
  have b₀ := sz.dom v
  exact b₀.2.1 ▸ (e _ b₀.1).1

#print axioms sizes
#print axioms Size.live

end Orbit

end YMCS.Level.PureGuard
