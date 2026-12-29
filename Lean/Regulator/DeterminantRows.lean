import QuadraticLabels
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

theorem actual_exponent {G : RootIndex l M → HighSeries l M}
    (b : Anchored s C G) (a : Tuning s C P)
    (X : Modes l M) (x : X ∈ Window.balls l M (P.δ/P.t)) :
    (∑' i, (vertices s G).term P X i) =
      Slice.test G P.t (atSource s P X) (atSource_small s P X x a) := by
  rw [← source_exponent s G b a X x]
  simp only [YMCS.PatchLaw.exponent,subset_univ,if_true,one_mul]

theorem read_built (c : Controls m H W) (a : Tuning s C P)
    (e : Slice.Expansion s W τ (allowed s) 1 1 L)
    (d : Relative W s 1 k (allowed s) D)
    (b : dataPrice s τ k (allowed s) ≤ C) (u : OutputUnits β l P.t)
    (X : Modes l M) (x : X ∈ Window.balls l M (P.δ/P.t)) :
    Complex.exp (∑' i, (vertices s (build s W (allowed s) L D)).term P X i) =
      varying W (density β k) P.t X := by
  have h := promote s (build_bound s W e d c (allowed_pos s).le le_rfl) b
  rw [actual_exponent s h a X x,build_value s W _ _ e d c (allowed_pos s).le le_rfl P.tp u,
    show s.σ * allowed s = scaleHigh s from rfl,atSource_back]

structure RawThree {α : Type} (V : Input (Free l M) α Colour.Triple ℂ) (src : α → Bool)
    (W : Form (Slice.bare l M τ energy 1 1)) (P : Parameters) (β : ℝ) (k : ℤ) : Prop where
  bound : YMCS.CountableRows.Row V P
  order : ∀ a, src a = true → 2 ≤ V.d a ∧ V.d a = V.p a
  both : ∀ X ∈ Window.balls l M (P.δ/P.t),
    Complex.exp (YMCS.SourceRows.part V P src false X) = varying W (density β 0) P.t X ∧
    Complex.exp (YMCS.SourceRows.part V P src false X + changePart V P src X) =
      varying W (density β k) P.t X

theorem raw_rows (c : Controls m H W) (a : Tuning s (price s τ k) P)
    (e : Slice.Expansion s W τ (allowed s) 1 1 L)
    (d : Relative W s 1 k (allowed s) D) (u : OutputUnits β l P.t) :
    RawThree (vertices s (withDet s W (allowed s) L D)) detFlag W P β k := by
  have b : dataPrice s τ k (allowed s) ≤ price s τ k := by
    unfold price
    linarith only [le_abs_self (dataPrice s τ k (allowed s)),
      abs_nonneg (dataPrice s τ (-k) (allowed s)),abs_nonneg (dataPrice s τ 0 (allowed s))]
  have y : dataPrice s τ 0 (allowed s) ≤ price s τ k := by
    unfold price
    linarith only [le_abs_self (dataPrice s τ 0 (allowed s)),
      abs_nonneg (dataPrice s τ k (allowed s)),abs_nonneg (dataPrice s τ (-k) (allowed s))]
  have f := quadratic W s d
  have r := vertex_row s _ (promote s (build_bound s W e f c (allowed_pos s).le le_rfl) b) a
  refine ⟨r,flagged s _,?_⟩
  intro X x
  constructor
  · rw [strip_terms W s]
    exact read_built W s c a e (trivial_det s W 1 _) y u X x
  · rw [changePart,withDet,recombine r]
    exact read_built W s c a e f b u X x

end
end YMCS.Torus.Vacuum.Comparison
