import LevelMomentPure
/-!
# Only the upper change of the subleading real correction is needed on the cap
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
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
open YMCS.Marked.FiniteLevel.FiveBox.LocalDet
open scoped ComplexConjugate
variable {U V W : Field M} {g : Frames M} {A : Field M → ℝ} {C : Schur.Cov M}
  {G : Dens M} {I : Laws M} {P : Plan l 1} {n k : ℕ} {J t ρ : ℝ}
variable {F : Field M → ℝ} {c q : ℝ} {hr : 0 < r}
variable {ht : 0 < t} {D : Field M → ℝ}
variable {s b u η : ℝ}

def Growth (D : Field M → ℝ) (s β : ℝ) (I : Laws M) (k : ℕ) (u b : ℝ) :=
  ∀ V ∈ Noise.region M s, remainderAt β I D V - remainderAt β I D 1 ≤
    u*k*energy V + b*Forest.count M

lemma RealChart.read (x : RealChart ht J ρ h β k I D) (inside : V ∈ tube M h) :
    ‖I.a V‖ = exp (remainderAt β I D V - β * D V) := by
  obtain ⟨G,c,_,p₀⟩ := x
  obtain ⟨g,v,b,e⟩ := inside
  exact (p₀ V g v b e).1

theorem Growth.upper (growth : Growth D s β I k u b)
    (x : RealChart ht J ρ h β k I D) (cover : Noise.region M s ⊆ tube M h)
    (hs : 0 < s) (hb : 0 < β) (cost : u*k + q*β ≤ c*β) (zero : D 1 = 0)
    (coer : ∀ V ∈ tube M h, c * energy V ≤ D V)
    (V : Field M) (nz : cappedWeight s I V ≠ 0) :
    cappedWeight s I V ≤ cappedWeight s I 1 * exp (b * Forest.count M) *
      Torus.gauge (q*β) V := by
  have active : V ∈ Noise.region M s := by
    by_contra e
    exact nz (Set.indicator_of_notMem e _)
  have inside := cover active
  have one := vacuum_in M hs.le
  rw [cappedWeight,Set.indicator_of_mem active,Set.indicator_of_mem one,x.read inside,
    x.read (cover one),zero,Torus.gauge,← exp_add,← exp_add,Real.exp_le_exp]
  linarith only [growth V active,mul_le_mul_of_nonneg_left (coer V inside) hb.le,
    mul_le_mul_of_nonneg_right cost (energy_nonneg V)]

theorem Growth.link (growth : Growth (actionAt P n β A G) s β I k u b)
    (old : P.Has n M β C A G) (inv : Slice.Admitted I.a) (inside : Interior P a h)
    (part : Correction ht J ρ h β k I (candidate n P.t β A G)) (coer : Coercive P h c)
    (cover : Noise.region M s ⊆ tube M h) (hs : 0 < s) (cap : 16 ≤ s*β)
    (hy : 0 < ρ) (width : h ≤ ρ) (deep : h ≤ P.y/2) (hJ : 0 ≤ J)
    (ready : BallReady β h) (level : (k:ℝ) ≤ β) (price₀ : ballPrice P ρ J ≤ b)
    (cost : u*k + q*β ≤ c*β) :
    Forest.LinkBall (cappedWeight s I) β b q := by
  have x := part.frames old inv inside
  obtain ⟨zero,lower⟩ := coer old
  exact ⟨fun _ near => x.floor (action_series inside deep old) ready hy width
    (deep.trans (half_le_self P.core.width.le)) hJ level price₀ hs cap near,
    growth.upper x cover hs ready.1 cost zero lower⟩

#print axioms Growth.upper
#print axioms Growth.link

end YMCS.Level.PureGuard
