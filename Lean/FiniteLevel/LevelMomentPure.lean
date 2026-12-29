import LevelMomentFloor
/-!
# Uniform stationary coercivity in the same gauges as the recorded histories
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

open YMCS.AnalyticHistory Propagation.Assembly.Moving

def Coercive (P : Plan l 1) (h c : ℝ) :=
  ∀ {M : Shape} {β : ℝ} {C : Schur.Cov M} {A : Field M → ℝ} {G : Dens M} {n},
    P.Has n M β C A G → actionAt P n β A G 1 = 0 ∧
    ∀ U ∈ tube M h, c*energy U ≤ actionAt P n β A G U

theorem Plan.vanish (old : P.Has n M β C A G) :
    actionAt P n β A G 1 = 0 := by
  have e := (P.core.disk old).germ.eq_of_nhds.trans
    (tower_properties (data (Route.ends P.hr P.hw old).1).2.1).2.2.1
  have j : Small P.q (rotate 1 (1 : Field M)) := by
    rw [neutral]
    intro i
    simpa only [Pi.one_apply,op.zero] using P.core.pos
  rw [actionAt,read_orbit (fixed_pairs P.core old) j,neutral,normalizedAction,e,zero_div]

theorem Plan.coercive (P : Plan l 1) (hl : 2 ≤ l.val) (sm : Gentle l 1) :
    ∃ h₀ c, 0 < h₀ ∧ 0 < c ∧ ∀ h, h ≤ h₀ → Coercive P h c := by
  obtain ⟨R₀,c₀,o,p,k₀,b₀⟩ := sm
  obtain ⟨u₀,z,v₀,j,e⟩ := stationary_lower hl zero_lt_one P.core o p k₀ b₀
  obtain ⟨h₀,m,f⟩ := inside (lt_min v₀ P.core.pos)
  refine ⟨h₀,z,m,j,?_⟩
  intro h small M β C A G n old
  refine ⟨Plan.vanish old,?_⟩
  rintro U ⟨g,u,b₁,eq⟩
  have r₀ : Small (min u₀ P.q) (rotate g U) := eq ▸ f (b₁.trans small)
  rw [actionAt,read_orbit (fixed_pairs P.core old) (small_mono r₀ (min_le_right _ _)),
    ← energy_rotated g U]
  exact e old _ (small_mono r₀ (min_le_left _ _))

#print axioms Plan.vanish
#print axioms Plan.coercive

end YMCS.Level.PureGuard
