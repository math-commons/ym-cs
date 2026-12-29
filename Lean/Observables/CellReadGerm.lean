import CellOrbitGerm

/-!
# Reading a stationary power series as a chart on compact fields
-/
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent.Stokes
open Torus Torus.Cells TreeQuotient Finset
open scoped Classical
variable {X : Type} [AddCommGroup X] {M : Shape} {l : ℕ+}
open Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing.MatrixData
open AnalyticHistory AnalyticHistory.Powers
variable {β τ : ℝ} {F : Torus.Field (fine l M) → ℝ}
    {C : Schur.Cov (fine l M)}

open Schur.Window
variable (D : Schur.Cov M)

open YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Ward.Path Torus.Vacuum.Slice.Continuation.Combined.Axial YMCS.SpatialCost
open YMCS.Descent.First
variable {k : ℤ} {p : Setup l τ k} {y : Site M}
    {a b : Row M} {q r : ℝ} {N : Shape}

variable {γ J μ K : ℝ}

variable {B : Branch l M β τ F} {x : Site (fine l M)}

open Filter Topology SeriesGradient
open scoped ContDiff
open Torus.Vacuum.Slice.Continuation Marked.XJ.Match.Compatible
open Torus.Vacuum.Germ AbsoluteComposition AbsoluteSeries RowSubstitution
variable {T : Torus.Field (fine l M) → ℝ} {E : Branch l M β τ T}
    {U : Torus.Field M → Torus.Field (fine l M)}

variable {G : AnglesAt l M} {S : EdgeRows l M} {Z : ℝ}


def derived (G : AnglesAt l M) (v : AngleSlot M) :=
  deriv (fun x : ℝ => realRead G (x • Ward.Scalar.basis v)) 0

def through (p : Setup l τ k) (G : AnglesAt l M) (V : Torus.Field M) :=
  realRead G (selectAngles p V)

def PricedAngles (l : ℕ+) (M : Shape) (r : ℝ) (h : 0 ≤ r) (q : ℝ)
    (G : AnglesAt l M) :=
  ∀ z, cost (siteCost r h (parent l M z.1.1)) (G z) ≤ q

lemma through_eval (s : SingleChart p.t) (G : AnglesAt l M)
    (u : AngleSlot M → ℝ) (h : ‖u‖ ≤ p.c) :
    through p G (expPoint p.t u) = realRead G u := by
  rw [through,select_on s u h]

lemma through_derivative (s : SingleChart p.t) (G : AnglesAt l M) :
    samples p (through p G) = derived G := by
  funext v
  apply Filter.EventuallyEq.deriv_eq
  have h : Tendsto (fun x : ℝ => x • Ward.Scalar.basis v) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0:ℝ))).smul
      (tendsto_const_nhds (x:=Ward.Scalar.basis v))
  filter_upwards [h.norm.eventually (ge_mem_nhds (by simpa using p.room.live))] with x e
  exact through_eval s G _ e

lemma through_cost (s : SingleChart p.t)
    (m : PricedAngles l M p.s₂.r p.s₂.disk.data.pos.le q G)
    (e : Axis) (x : Site (fine l M)) (i : Axis) :
    LocalRead p (parent l M x) q (angleEntry (through p G) e x i) := by
  refine ⟨projectReal (G ((x,i),e)),(project_price _ (G ((x,i),e))).trans (m ((x,i),e)),?_⟩
  intro u h b
  rw [project_read,angleEntry,through_eval s G u h]
  rfl

lemma through_frame (s : SingleChart p.t) (v : ClassicalEdge p B E U)
    (m : PricedAngles l M p.s₂.r p.s₂.disk.data.pos.le q G) (b : q ≤ 1)
    (z : ∀ j, AbsoluteSeries.entry 0 (G j) = 0) (w : MatchesNear B p.t G) :
    InFrame p U (through p G) ∧ through p G 1 = 0 := by
  have t : ∀ j, ‖G j‖ ≤ 1 := fun j => (boundNorm _ _).trans ((m j).trans b)
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro _ ⟨u,h,rfl⟩
    rw [through_eval s G u h]
    exact (stays t z (h.trans (chart_small p).le)).trans h
  · rintro _ ⟨u,h,rfl⟩
    rw [through_eval s G u h]
    exact on_chart v w u h
  rw [← exp_zero p.t,through_eval s G 0 (by simpa using p.room.live.le)]
  exact norm_le_zero_iff.mp (by simpa using stays t z (v := 0) (by simp))

#print axioms through_eval
#print axioms through_derivative
#print axioms through_cost
#print axioms through_frame

end YMCS.Descent.Stokes
