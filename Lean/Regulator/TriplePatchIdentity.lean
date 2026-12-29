import TripleBounds
import PairOnPatch
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {a₁ : ℝ} {hr : 0 ≤ a₁}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}

open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
variable {J : Laws (fine l M)} {T : Profile (fine l M)} {W₀ : Comparison.Window l M}

variable {m₁ H₁ : ℝ} {s₁ s₂ : Scale l m₁ H₁} {R : ℝ}
  {S : YMCS.AnalyticHistory.Map (fine l M) M}
  {h : 0 < r} {D₀ δ₀ J₀ D₁ D₂ μ ν θ : ℝ}
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)

open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
variable {A₀ : Frame.Chart} {v w : Level} {U U' : Sub v w} {n : ℕ}
  {k : ℤ} {cuts : ℕ → ℝ} {N : Shape} {β₀ d₀ ξ L₀ T₀ : ℝ} {T₁ : Parameters}

namespace Combined
variable {j : ℤ} {C₁ : ℝ}
variable (geo : Geometry s₁ s₂ τ h D K R D₀ δ₀ J₀ ρ t b d₀ y k)
    (ht : 0 < τ) (hl : 2 ≤ l.val) (upper : 0 < Λ)
    (ds : Conversion.Disk t J₀) (ang : J₀*t ≤ 1) (lo : 0 ≤ θ)
    (eq : s₂.r = s₁.r) (rate : s₂.r ≤ r)
    (dr : s₁.r ≤ r*(1/l.val)) (budget : BudgetAt s₁ r D R D₂ t)
    (grid : ∀ k : ℤ, Grid l s₁.disk.data.pos t k (k.natAbs*C₁)) (p : 0 ≤ T₀)

def Expanded (t a d₀ : ℝ) (k : ℤ) (n : ℕ) (v : Level) (x : Rows v.grid)
    (c : LawIndex → ℂ) (J : Laws v.grid) :=
  ∀ i, PatchLive (component J i) t d₀ ∧ c i ≠ 0 ∧
    ∀ u, ‖u‖ ≤ a → component J i (expPoint t u) =
      c i * Complex.exp (-(candidate n t v.coupling v.action v.rows (expPoint t u):ℂ) +
        sumAt (x i) u) * detPair (leftLevel k i) (rightLevel k i) (expPoint t u)

lemma Initial.regular (e : Initial k t d₀) (i : LawIndex) :
    PatchLive (detPair (M := M) (leftLevel k i) (rightLevel k i)) t d₀ := by
  have w : component (Laws.start M 0 k) i = detPair (leftLevel k i) (rightLevel k i) := by
    funext U
    simp [initial_product,gauge]
  rw [← w]
  exact e i

include geo in
theorem extend_three (init : Initial k t d₀) :
    ∃ a, 0 < a ∧ a < d₀ ∧ a ≤ b ∧ ∀ {n v},
      Level.reached l τ h s₁.disk.data.pos D K R D₀ δ₀ J₀ ρ t n v →
      ∀ {x c J}, HasRows t d₀ k v x c J → Expanded t a d₀ k n v x c J := by
  obtain ⟨s,L,w,m,H,W,q,d,c,_,_,_⟩ := geo.cores
  have p := lt_min geo.pos (div_pos c.width geo.gate.pos)
  have k₁ := (half_lt_self p).trans_le (min_le_left _ _)
  refine ⟨_,half_pos p,k₁,k₁.le.trans geo.width,?_⟩
  rintro n v old x c₀ J f i
  obtain ⟨j,h,g⟩ := f i
  refine ⟨j,h,fun u hu => ?_⟩
  have hb := (Schur.history (tower_properties (Slice.data (Route.ends _ _ old).1).2.1).1).1
  exact pair_on_patch geo.gate geo.pos (geo.width.trans_lt geo.upper) c.width hb
    (c.disk old) g j (init.regular i) (hu.trans_lt (half_lt_self p))

end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
