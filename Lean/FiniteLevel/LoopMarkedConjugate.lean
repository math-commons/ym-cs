import LoopMarkedFixedGauge

/-!
# A local angular chart for a rotation, a stationary angle and a fluctuating displacement
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Stable
open YMCS.Triple YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Germ
open scoped ContDiff
variable {r : ℝ} (hr : 0 < r)
variable {ι : Type} [Fintype ι]
open Cells Slice Slice.Continuation Comparison
open YMCS.MeanSeries YMCS.Ward.Path
variable {l : ℕ+} {M : Shape} {β τ t b ε δ : ℝ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β τ A}
variable {m H m₀ H₀ R K : ℝ} {s₀ s : Scale l m H}
    {A₀ : Field (fine l M) → ℝ} {E₀ : Branch l M β τ A₀} {W₀ : Comparison.Window l M}
    (mv : Move s₀ s R K t b ε δ E₀ E W₀)
variable {G : Field (fine l M) → ℂ} (adm : Slice.Admitted G)
open Prediction

open LatticePaths
variable (W : CoreForm E t 0)
open ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.Marked.Analytic
variable {L : JointLift l M} (src : ExactSource s E t b ε δ G)
    (hrd : ReadsLift s E t b ε δ L) (hb : 0 < b)
    {C : Contour (fine l M)} {F : Series (AngleSlot (fine l M))}
    (f : FieldSeries t b C.value F)
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.Evaluation
variable {n : ℕ} (P : Fin n → TwoFields.Mixed l M (AngleSlot M))
    (O : First l M)
variable {σ : ℝ} (hσ : 0 ≤ σ) (rt : σ ≤ rateOut s)
    (q : Fin n → Site (fine l M)) (o : Site (fine l M))
    (ok : ∀ i, incident (TwoFields.corners l M) P q hσ i ≤ quota s / 2)
variable (same : s.r = s₀.r)
variable {J : Type} {U : TwoFields.Mixed l M J} {φ ψ₀ : Modes l M → ℂ}
variable {ψ : Field (fine l M) → ℂ}
variable {N : Shape}

variable (R₀ : J → Prop) (x : J → ℂ) (hx : disk x) (Y : Series J)

variable {d : ℕ} {A₁ : Fin n → TwoFields.Mixed l M J}
    {v : AngleSlot M → ℝ} (B : CoreForm E t v) (hv : ‖v‖ ≤ b)
    (e : AngleSlot M ↪ J) (he : ∀ i, x (e i) = v i) (clear : ∀ i, ¬ R₀ (e i))

variable (p : J → Point (fine l M) 1) (same₀ : ∀ i, p (e i) = TwoFields.corners l M i)
    (a₀ : ∀ i, incident p A₁ q hσ i ≤ quota s / 2)
open YMCS.RowSubstitution

open ScoreRows ScoreRows.Propagation ScoreRows.Propagation.Assembly Conversion
variable {ρ : ℝ} (d₀ : Original s E t b ρ hσ L)
   (read : FieldSeries (rawRadius s ρ) 1 ψ F)

open YMCS.Descent YMCS.Descent.Chart YMCS.Descent.Stokes YMCS.Descent.First
open ScoreRows.Propagation.Assembly.Smoothing
open YMCS.SeriesGradient
open YMCS.Marked.XJ.Match.Compatible.LocalLift

open Assembly.Smoothing.MatrixData
variable {P₀ : Potential l M} {D₀ : AnglesAt l M}
  (f₀ : Chart.Follows E₀ P₀ (t/2) D₀)


open Angular

def wall (x : Smoothing.Triple) :=
  let g := ScoreRows.link (part 0 x)
  g * Angular.put (part 2 x) * g⁻¹ * Angular.put (part 1 x)

def wallEntry (j : Axis) (x : Smoothing.Triple) : ℂ :=
  Angular.angle (wall x) j

lemma wall_one : wall 0 = 1 := by simp [wall,part_zero,Angular.put_zero]

lemma wall_at : LinkAt wall 0 := by
  have z (i : Axis) : LinkAt (fun x : Smoothing.Triple => Angular.put (part i x)) 0 := by
    intro j k
    exact (Angular.put_at j k).comp 0 (part_regular i)
  have f := Assembly.Smoothing.regular 0
  exact ((f.mul (z 2)).mul f.rev).mul (z 1)

lemma wall_regular (j : Axis) : ContDiffAt ℝ ω (wallEntry j) 0 :=
  Germ.cx (contDiffAt_pi.mp (Angular.analytic_angle wall_at wall_one) j)

lemma wall_back : ∀ᶠ x in 𝓝 (0:Smoothing.Triple),
    Angular.put (Angular.angle (wall x)) = wall x ∧
    Angular.angle (Angular.put (part 1 x)) = part 1 x := by
  have t₁ : Tendsto wall (𝓝 0) (𝓝 1) := by
    rw [tendsto_subtype_rng,← wall_one]
    exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      (wall_at i j).continuousAt.tendsto
  exact (t₁.eventually Angular.angle_put).and
    ((part_regular 1).continuousAt.tendsto.eventually undo_entry)

structure WallDisk (a : ℝ) (F : Axis → Series Smoothing.Index) : Prop where
  pos : 0 < a
  price : ∀ j, ‖F j‖ ≤ 1
  reads : ∀ j, LocalTaylor.Realizes (wallEntry j) a (F j)
  back : ∀ x : Smoothing.Triple, ‖x‖ ≤ a →
    Angular.put (Angular.angle (wall x)) = wall x ∧
    Angular.angle (Angular.put (part 1 x)) = part 1 x

lemma wall_disk : ∃ a, ∃ F, WallDisk a F := by
  have h (i : Axis) : ∀ᶠ a in 𝓝[>] (0:ℝ),
      ∃ T, ‖T‖ ≤ 1 ∧ LocalTaylor.Realizes (wallEntry i) a T := by
    obtain ⟨R,p,f⟩ := LocalTaylor.small_cube (wall_regular i)
      (by simp [wallEntry,wall_one,Angular.angle_one]) one_pos
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p),self_mem_nhdsWithin]
      with b hb x using f b (le_of_lt x) hb.le
  obtain ⟨d,hd,y⟩ := Metric.eventually_nhds_iff.mp wall_back
  have v : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a := self_mem_nhdsWithin
  have r₁ : ∀ᶠ a in 𝓝[>] (0:ℝ), a < d := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)
  obtain ⟨a,p,k,t⟩ := (v.and (r₁.and (eventually_all.mpr h))).exists
  choose F w z using t
  exact ⟨a,F,p,w,z,fun x hx => y (by simpa using hx.trans_lt k)⟩

#print axioms wall_one
#print axioms wall_at
#print axioms wall_regular
#print axioms wall_back
#print axioms wall_disk
end YMCS.Torus.WilsonLoop.Marked.Ball.Stable
