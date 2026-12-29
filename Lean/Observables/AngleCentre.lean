import AngleInput

/-!
# Changing coordinates inside the selected center series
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
open ScoreRows Torus.Vacuum.Slice.Continuation MeanSeries Evaluation
open ImplicitRows
variable {d r₀ Z₀ t₀ : ℝ} {Y : Displacement l M}

def entryPoint (b δ : ℝ) (u : Row M) : Row M :=
  fun j => b⁻¹ * feed (δ • u) j.1 j.2

lemma feed_limit : Tendsto (feed (M:=M)) (𝓝 0) (𝓝 0) :=
  feed_zero ▸ feed_regular.continuousAt.tendsto

lemma entry_limit (b δ : ℝ) :
    Tendsto (entryPoint (M:=M) b δ) (𝓝 0) (𝓝 0) := by
  have x : Tendsto (fun u : Row M => δ • u) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=δ)).smul (tendsto_id (x:=𝓝 (0:Row M)))
  refine tendsto_pi_nhds.mpr fun j => ?_
  have k := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (feed_limit.comp x) j.1) j.2
  simpa using! (tendsto_const_nhds (x:=b⁻¹)).mul k

lemma entry_eq (hd : 0 < d) (ht : 0 < t₀) (δ : ℝ) (u : Row M) :
    atField t₀ (d • entryPoint (t₀*d) δ u) = feed (δ • u) := by
  funext e i
  change t₀ * (d * ((t₀*d)⁻¹ * feed (δ • u) e i)) = _
  rw [← mul_assoc,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

lemma raw_zero (z : ReadsCenter B t₀ Y) (i : Slot l M) :
    AbsoluteSeries.entry 0 (Y i) = 0 := by
  have u : Propagation.Box (0 : Row M) := fun _ => by simp
  rw [← read_zero _ u,z.self_of_nhds u i]
  simp [atField,selected_zero]

def Initial (hr : 0 ≤ r) (a δ : ℝ) (B : Branch l M β τ F)
    (J : Displacement l M) :=
  Rows loc (rawMark l M) hr a J ∧
  ∀ᶠ u in 𝓝 (0 : Row M), ∀ i : Slot l M,
    evaluateReal (J i) u = (selected B (feed (δ • u)) i.1 i.2 : ℂ)

theorem raw_series (hr : 0 ≤ r) (h₀ : 0 < r₀) (h : r ≤ r₀)
    (z : ReadsCenter B t₀ Y) (m : Rows loc (rawMark l M) h₀.le Z₀ Y)
    (ht : 0 < t₀) (hd : 0 < d) (p : d ≤ 1) (s : d*Z₀ ≤ a)
    (f : InputDisk δ (t₀*d)) : ∃ V, Initial hr a δ B V := by
  obtain ⟨J,c,e⟩ := input_series hr (mul_pos ht hd) f l M
  refine ⟨fun i => subst (Degrees.dilate d (Y i)) J,?_,?_⟩
  · intro i
    have q := AbsoluteComposition.move (rawMark l M) hr (rawMark l M) h₀.le
      {loc i} id (Degrees.dilate d (Y i)) J
      (fun _ _ => mul_le_mul_of_nonneg_right h dist_nonneg) c
    rw [Set.image_id] at q
    exact q.trans ((dilate_vanish _ (raw_zero z i) hd p).trans
      ((mul_le_mul_of_nonneg_left (m i) hd.le).trans s))
  have g := entry_limit (M:=M) (t₀*d) δ
  have j : Tendsto (fun u : Row M => d • entryPoint (t₀*d) δ u) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=d)).smul g
  filter_upwards [Propagation.boxes,g.eventually Propagation.boxes,
    j.eventually Propagation.boxes,j.eventually z] with u hu hv hx y i
  have b (k) : evaluate (unitPoint u hu) (J k) = (entryPoint (t₀*d) δ u k : ℂ) := by
    rw [← eval_eq,e u hu]
    rfl
  rw [apply_rows (fun k => (boundNorm _ _).trans (c k)) hu hv b,eval_eq _ _ hv,
    dilate_read hd.le p,on_ray _ _ _ hx,y hx i,entry_eq hd ht]

#print axioms feed_limit
#print axioms entry_limit
#print axioms entry_eq
#print axioms raw_zero
#print axioms raw_series

end YMCS.Descent.Chart
