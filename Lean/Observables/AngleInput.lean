import AngleBudget

/-!
# A common radius for all coarse links and periods
-/
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent.Chart
open Torus Torus.Cells Finset Filter Topology
open scoped Classical ContDiff
open Torus.Vacuum Torus.Vacuum.Slice Torus.Vacuum.Germ
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing Assembly.Smoothing.MatrixData Assembly.Moving
open AnalyticHistory AnalyticHistory.Powers
open YMCS.Ward.Path YMCS.SpatialCost
open YMCS.Marked.XJ.Match.Compatible.LocalLift
open Marked.XJ.Match.Compatible
open AbsoluteComposition AbsoluteSeries RowSubstitution SeriesGradient Degrees
open Stokes First
variable {M : Shape} {l : ℕ+} {τ β r a b c Z μ δ t : ℝ}
    {F : Torus.Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    {B : Branch l M β τ F} {P : Potential l M} {S : EdgeRows l M}
open ImplicitRows
open ScoreRows Torus.Vacuum.Slice.Continuation MeanSeries Evaluation

def feed (u : Row M) : Space M := fun e => Angular.test (assemble M u e)

lemma feed_zero : feed (M:=M) 0 = 0 := by
  funext e
  rw [feed,map_zero]
  exact Angular.test_zero

lemma feed_regular : ContDiffAt ℝ ω (feed (M:=M)) 0 := by
  apply contDiffAt_pi.mpr
  intro e
  have t : ContDiffAt ℝ ω (fun x => assemble M x e) 0 :=
    contDiffAt_pi.mp (assemble M).contDiff.contDiffAt e
  exact Angular.analytic.comp (f := fun x => assemble M x e) 0 t

lemma feed_ray (v : Row M) : HasDerivAt (fun t : ℝ => feed (t • v)) (assemble M v) 0 := by
  apply hasDerivAt_pi.mpr
  intro e
  have a : HasFDerivAt Angular.test (ContinuousLinearMap.id ℝ Angular.R)
      ((0:ℝ) • assemble M v e) := by rw [zero_smul]; exact Angular.linear
  exact HasFDerivAt.comp_hasDerivAt (l := Angular.test)
    (l' := ContinuousLinearMap.id ℝ Angular.R) 0 a (ray_linear (assemble M v e))

def InputDisk (δ b : ℝ) :=
  ∀ i, ∃ T, ‖T‖ ≤ b ∧ LocalTaylor.Realizes (Conversion.component Angular.test i) δ T

theorem input_disk (hb : 0 < b) : ∀ᶠ δ in 𝓝[>] (0:ℝ), InputDisk δ b := by
  refine eventually_all.mpr fun i => ?_
  obtain ⟨s,z,_⟩ := Conversion.component_jet _ i Conversion.incoming
  obtain ⟨R,p,f⟩ := LocalTaylor.small_cube s z hb
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p),self_mem_nhdsWithin]
    with d hd x using f d (le_of_lt x) hd.le

theorem input_series (hr : 0 ≤ r) (hb : 0 < b) (a : InputDisk δ b)
    (l : ℕ+) (M : Shape) :
    ∃ J : AngleSlot M → OutputSeries M, Rows (rawMark l M) (rawMark l M) hr 1 J ∧
      ∀ u, Propagation.Box u → ∀ j, evaluateReal (J j) u =
        (b⁻¹ * feed (δ • u) j.1 j.2 : ℝ) := by
  choose T c d using a
  let L (e : Site M × Axis) (i : Axis) : OutputSeries M := letter (e,i) 1
  have f (j : AngleSlot M) (k : Axis) :
      cost (w (rawMark l M) hr {rawMark l M j}) (L j.1 k) ≤ 1 := by
    unfold L
    rw [letter,atomCost]
    simp [w,Finsupp.support_single,rawMark]
  refine ⟨fun j => b⁻¹ • subst (T j.2) (L j.1),?_,?_⟩
  · intro j
    have x := (controls (rawMark l M) hr {rawMark l M j} (fun _ => rawMark l M j)
      (T j.2) (L j.1) (by simp) (f j)).2
    rw [scaleCost,abs_of_pos (inv_pos.mpr hb)]
    exact (mul_le_mul_of_nonneg_left (x.trans (by simpa using c j.2)) (inv_pos.mpr hb).le).trans_eq
      (inv_mul_cancel₀ hb.ne')
  intro u hu j
  let v := assemble M u j.1
  have hv : Propagation.Box v := fun k => hu (j.1,k)
  have z (k) : evaluate (unitPoint u hu) (L j.1 k) = (v k:ℂ) := by
    unfold L
    rw [letter_eval,mul_one]
    rfl
  rw [eval_eq _ _ hu,map_smul,← eval_eq,apply_rows (fun k => (boundNorm _ _).trans (f j k))
    hu hv z,eval_eq _ _ hv,d _ _ hv,Complex.real_smul,Complex.ofReal_mul]
  rfl

#print axioms feed_zero
#print axioms feed_regular
#print axioms feed_ray
#print axioms input_disk
#print axioms input_series

end YMCS.Descent.Chart
