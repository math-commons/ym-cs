import MassTransfer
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

open Forest.Coupling
variable {m : ℕ+} {B γ A : ℝ}

/-- The comparison torus can be continued j extra times, independently
of the number of steps from the original grid to the target. -/
def Reduction (p : Setup l τ k) (m : ℕ+) (D C E K : ℝ) :=
  ∀ a V : ℝ, 0 < a → 0 < V → ∃ T : ℝ, 0 < T ∧
    ∀ᶠ F : ℝ in atTop, ∀ M, WindowSize a V F M →
      ∃ (j : ℕ) (B : ℝ), T ≤ B ∧ B ≤ T*l.val ∧ F = B*l.val^j ∧
        Tall (2*(l.val^j*m.val)) M ∧
        ∀ n : ℕ, (∃ x y, Quoted p D M F n x y) ∧
          (∃ d, Anchor p (doubled m) B (n+j) C d) ∧
          (∃ h, Anchor p (halved m) B (n+j) E h) ∧
          ∀ x y d h, Quoted p D M F n x y →
            Anchor p (doubled m) B (n+j) C d → Anchor p (halved m) B (n+j) E h →
            relativeMass l k M F n y ≤ exp (p.base + allowance m V (T*l.val) C E K +
              p.rate D * (count M/F^3) * F + remainder (copies l m j M) x (d n) (h n))

theorem ReadyMass.reduce {C E K : ℝ} (s : ReadyMass p m D C E K)
    (hl : 2 ≤ l.val) : Reduction p m D C E K := by
  intro a V ha hv
  obtain ⟨T,r⟩ := eventually_atTop.mp (s.2.and ((eventually_ge_atTop (1:ℝ)).and
    (eventually_ge_atTop (2*(m.val:ℝ)/a))))
  obtain ⟨_,v,g⟩ := r T le_rfl
  have b := zero_lt_one.trans_le v
  refine ⟨T,b,?_⟩
  filter_upwards [uniform_stop s.1 ha hv,eventually_ge_atTop T] with F u f M shape
  obtain ⟨j,B,q,w,e,t⟩ := scale_choice hl f b ((div_le_iff₀' ha).mp g) ha shape
  subst F
  refine ⟨j,B,q,w,rfl,t,fun n => ?_⟩
  obtain ⟨d,h,i⟩ := (r B q).1 (n+j)
  exact ⟨u _ shape _,d,h,fun _ _ _ _ z x y =>
    mass_transfer (b.trans_le q) w hv shape t x y i z⟩

def PhysicalReduction (l : ℕ+) (τ : ℝ) (k : ℤ) :=
  ∃ (p : Setup l τ k) (m : ℕ+) (D C E K : ℝ),
    ReadyMass p m D C E K ∧ Reduction p m D C E K

theorem ByMatrices.physical (d : ByMatrices l τ k) (hl : 32 ≤ l.val) :
    PhysicalReduction l τ k := by
  obtain ⟨p,m,D,C,E,K,h⟩ := d.ready_mass hl
  exact ⟨p,m,D,C,E,K,h,h.reduce (by omega)⟩

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
