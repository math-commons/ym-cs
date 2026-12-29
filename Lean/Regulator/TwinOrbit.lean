import TwinRoot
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

def seen (p : Setup l τ k) (M : Shape) (f : AngleBox M p.c → ℂ) (S : Set ℂ) :=
  {U : Field M | ∃ u, Presents p U u ∧ f u ∈ S}

lemma angle_space (p : Setup l τ k) (M : Shape) : CompactSpace (AngleBox M p.c) := by
  have i : IsCompact {u : AngleSlot M → ℝ | ‖u‖ ≤ p.c} := by
    simpa only [Metric.closedBall,dist_zero_right] using
      isCompact_closedBall (0 : AngleSlot M → ℝ) p.c
  exact isCompact_iff_compactSpace.mp i

lemma seen_closed (p : Setup l τ k) (M : Shape)
    {f : AngleBox M p.c → ℂ} (h : Continuous f) {S : Set ℂ} (v : IsClosed S) :
    IsClosed (seen p M f S) := by
  letI := angle_space p M
  let X := Field M × AngleBox M p.c × Frames M
  have i : Continuous (expPoint (M := M) p.t) :=
    continuous_iff_continuousAt.mpr (fun u => limit_fields (exp_at p.t u))
  have j : Continuous (fun z : X => expPoint p.t z.2.1.val) :=
    i.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
  have g : Continuous (fun z : X => rotate z.2.2 z.1) := by
    apply continuous_pi
    intro a
    unfold rotate X
    fun_prop
  have a := isClosed_eq j g
  have b := v.preimage (h.comp (continuous_fst.comp (continuous_snd (X := Field M)
    (Y := AngleBox M p.c × Frames M))))
  have z := (IsClosed.isCompact (a.inter b)).image (continuous_fst (X := Field M)
    (Y := AngleBox M p.c × Frames M))
  apply IsCompact.isClosed
  convert z using 1
  ext U
  constructor
  · rintro ⟨u,⟨G,e⟩,o⟩
    exact ⟨(U,u,G),⟨e,o⟩,rfl⟩
  rintro ⟨⟨V,u,G⟩,⟨e,o⟩,rfl⟩
  exact ⟨u,⟨G,e⟩,o⟩

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
