import MassRemainder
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

def UniformMass (p : Setup l τ k) :=
  ∃ R : ℝ, ∀ a V : ℝ, 0 < a → 0 < V → ∃ A : ℝ,
    ∀ᶠ F : ℝ in atTop, ∀ M, WindowSize a V F M → ∀ n,
      ∃ x y, Stopped p M F n x y ∧
        relativeMass l k M F n y ≤ exp (A + R * (count M/F^3) * F)

/-- Sufficient additional input. Select a compatible triple among the
nonempty sets furnished by Reduction. No target partition function or
target signed expectation enters the test on the charges. -/
def Matching (p : Setup l τ k) (m : ℕ+) (D C E : ℝ) :=
  ∀ a V T : ℝ, 0 < a → 0 < V → 0 < T → ∃ L : ℝ, 0 ≤ L ∧
    ∀ᶠ F : ℝ in atTop, ∀ M, WindowSize a V F M → ∀ (j : ℕ) (B : ℝ),
      T ≤ B → B ≤ T*l.val → F = B*l.val^j → Tall (2*(l.val^j*m.val)) M →
      ∀ n : ℕ, (∃ x y, Quoted p D M F n x y) →
        (∃ d, Anchor p (doubled m) B (n+j) C d) →
        (∃ h, Anchor p (halved m) B (n+j) E h) →
        ∃ x y d h, Charges p M F n x y ∧ Quoted p D M F n (x n) y ∧
          Anchor p (doubled m) B (n+j) C d ∧ Anchor p (halved m) B (n+j) E h ∧
          ChargeBound (copies l m j M) n x d h L

theorem Reduction.uniform {C E K : ℝ} (r : Reduction p m D C E K)
    (cover : Matching p m D C E) : UniformMass p := by
  refine ⟨p.rate D,?_⟩
  intro a V ha hv
  obtain ⟨T,b,u⟩ := r a V ha hv
  obtain ⟨L,v,g⟩ := cover a V T ha hv b
  let W := V*(T*l.val)^3/count (doubled m)
  refine ⟨p.base + allowance m V (T*l.val) C E K + (1+22*W)*L,?_⟩
  filter_upwards [u,g] with F s t M z n
  obtain ⟨j,B,q,w,e,y,f⟩ := s M z
  obtain ⟨t₁,t₂,t₃,price⟩ := f n
  obtain ⟨x,Y,d,h,xs,xq,ds,hs,pay⟩ := t M z j B q w e y n t₁ t₂ t₃
  have a₀ := pay.sum (copies_pos ..).le xs.zero ds.zero hs.zero
  have a₁ : copies l m j M ≤ W :=
    copies_bound l m (b.trans_le q) hv w (e ▸ z : WindowSize a V (B*l.val^j) M)
  refine ⟨x n,Y,xq.1,(price _ _ _ _ xq ds hs).trans (exp_le_exp.mpr ?_)⟩
  linarith only [a₀,mul_le_mul_of_nonneg_right a₁ v]

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
