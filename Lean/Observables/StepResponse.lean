import StepSchedule

/-!
# The first variation exists for each admissible choice of frame
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical NNReal YMCS.AbsoluteSeries
namespace YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Slice YMCS.Torus.Vacuum.Slice.Continuation
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.AbsoluteComposition YMCS.SpatialCost YMCS.Evaluation
open YMCS.MeanSeries YMCS.Ward.Path YMCS.Ward.Curvature
open YMCS.AbsoluteSeries YMCS.RowSubstitution
variable {k : ℤ} {l : ℕ+} {τ : ℝ} {p : Setup l τ k}
variable {M N P : Shape} {i j d n : ℕ} {C D K q : ℝ}
variable {X : Atlas l N} {V : Views l N}
variable {x : Site M} {y : Site N} {f g : Field M → ℂ} {S : Field M → Field N}

variable {B : Moves l N} {G : Field N → ℂ} {m : ℕ} {vac : Prop}
variable {u : Site (subGrid l N n)} {z : RootsAt l N} {R : Reports l N}

open YMCS.Torus.Prediction
open YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation
variable {v : AngleSlot M → ℝ} {A : ℝ → AngleSlot M → ℝ}

variable {Y : Field M → ℝ} {β : ℝ} {T : Field N → Field M}
variable {J : Visits l N} {U : Actions l N} {Y₁ : Field (subGrid l N d) → ℝ}
variable {T₁ : Field N → Field (subGrid l N d)}


open scoped ContDiff

def derivatives (p : Setup l τ k) (B : Moves l N) : Columns l N :=
  fun i j => deriv (fun t : ℝ => B i (expPoint p.t (t • Ward.Scalar.basis j))) 0

lemma local_analytic {g : Field M → ℝ} (v : LocalRead p x C (fun U => (g U : ℂ))) :
    ContDiffAt ℝ ω (fun u => g (expPoint p.t u)) 0 := by
  obtain ⟨F,_,h⟩ := v
  have u := Germ.real (SeriesGradient.analytic_eval F
    (u := 0) (by rw [norm_zero];exact zero_lt_one))
  apply u.congr_of_eventuallyEq
  filter_upwards [tendsto_id.norm.eventually
    (ge_mem_nhds (by simpa using p.room.live : ‖(0 : AngleSlot M → ℝ)‖ < p.c))] with t b
  have e := unit_box (b.trans (chart_small p).le)
  simp only [SeriesGradient.eval_eq F t e,h t b e,Complex.ofReal_re]

theorem Steps.response (v : Steps p V B q d) : ResponseAt p B (derivatives p B) d := by
  intro i h j
  have w : ContDiffAt ℝ ω (fun u => B i (expPoint p.t u)) 0 := by
    apply contDiffAt_pi.mpr
    rintro ⟨⟨x,r⟩,c⟩
    exact local_analytic (g:=fun U => B i U ((x,r),c)) ((v.step i h).rows c x r)
  have g := w.differentiableAt (by simp)
  have z := ray_at (Ward.Scalar.basis j)
  apply DifferentiableAt.hasDerivAt
  have b : DifferentiableAt ℝ (fun u => B i (expPoint p.t u)) ((0:ℝ) • Ward.Scalar.basis j) := by
    simpa using g
  have result := b.comp (0:ℝ) z.differentiableAt
  exact result

def Gauges (p : Setup l τ k) (U : Actions l N) (B : Moves l N) (q : ℝ) (d : ℕ) :=
  ∀ i < d, InFrame p (U i) (B i) ∧ B i 1 = 0 ∧
    ∀ c x j, LocalRead p (priorSite l N i x) q (angleEntry (B i) c x j)

lemma ScheduleAt.travels (h : ScheduleAt p Y β T d J U)
    (g : Gauges p U B q d) (a : i < d) :
    Travel p (B i) (priorSite l N i) q := by
  obtain ⟨v,b,f⟩ := g i a
  exact ⟨v.stays,b,fun W e w =>
    frame_join ((h.step i a).pure e w) (v.matchAt W e),f⟩

#print axioms local_analytic
#print axioms Steps.response
#print axioms ScheduleAt.travels

end YMCS.Marked.XJ.Match.Compatible.LocalLift
