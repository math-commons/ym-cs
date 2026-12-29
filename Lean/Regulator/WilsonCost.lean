import UniformSource
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+}

open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.Degrees YMCS.Vertices
open YMCS.Ward
variable {τ : ℝ} (W : Form (Slice.bare l M τ energy 1 1))

variable {z m H β : ℝ} (s : Scale l m H) {k : ℤ}
    {D : Site (fine l M) → HighSeries l M}

open YMCS.RootCount YMCS.PhysicalRows YMCS.Ward.Path
variable {L : Origin l M → HighSeries l M} {P Q : Parameters} {C q : ℝ}

variable [LinearOrder (Free l M)]

/-- Every field in Ω is evaluated on the same true Haar window. The
parameter object Q is the source test, on exactly the balls of P. -/
structure WilsonStep (s : Scale l m H) (T : UnitWilson l M τ) (Ω : Set (Field M))
    (k : ℤ) (β B t : ℝ) (E : Window l M) where
  P : Parameters
  Q : Parameters
  tuned : Tuning s (price s τ k) P
  tuneT : P.t = t
  width : P.δ = windowWidth s τ k
  disk : P.u = P.δ
  matched : Setup P Q (alpha s (price s τ k)*B)
  actual : ∀ V ∈ Ω, Accounted s T P k β E V
  form : Form (Slice.bare l M τ energy 1 1)
  control : Controls m H form
  atOne : Identifies E form Q.t (Q.δ/Q.t)
  inputs : FourSources (Laws.start (fine l M) β k) form Q (alpha s (price s τ k)*B)

variable {T : UnitWilson l M τ} {t B : ℝ} {E : Window l M} {Ω : Set (Field M)}

theorem certify (u : Tuning s (price s τ k) P) (d : P.t = t)
    (e : P.δ = windowWidth s τ k) (c : P.u = P.δ)
    (p : Setup P Q (alpha s (price s τ k)*B)) (b : OutputUnits β l t)
    (z : 1 ∈ Ω) (a : ∀ V ∈ Ω, Accounted s T P k β E V) :
    Nonempty (WilsonStep s T Ω k β B t E) := by
  have j := a 1 z
  rw [Accounted,center_one] at j
  obtain ⟨H',h,r,_⟩ := j
  rw [← d] at b
  obtain ⟨g⟩ := first_sources H' s h u b p
  refine ⟨P,Q,u,d,e,c,p,a,H',h,?_,g⟩
  rw [p.step,p.size]
  exact r

namespace WilsonStep

variable {s : Scale l m H} (d : WilsonStep s T Ω k β B t E)

lemma time_eq : d.Q.t = t := d.matched.step.trans d.tuneT

include d in
theorem loss (h : 0 ≤ heat τ t) :
    ((Laws.start (fine l M) β k).out E.cut h).live 1 ∧
    |((Laws.start (fine l M) β k).out E.cut h).loss 1| ≤
      oneStepCost l (alpha s (price s τ k)) * Fintype.card (Site M) / B^2 := by
  have g := d.time_eq
  have u : 0 ≤ heat τ d.Q.t := by rw [g]; exact h
  have a := first_loss d.form u d.inputs d.atOne
  simpa only [g] using a

end WilsonStep

end
end YMCS.Torus.Vacuum.Comparison
