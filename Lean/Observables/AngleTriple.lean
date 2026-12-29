import AngleCentre

/-!
# Three inputs to the rotation in each oriented fine edge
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

def triple {X : Type} (u v w : Axis → X) (j : Index) :=
  if j.1 = 0 then u j.2 else if j.1 = 1 then v j.2 else w j.2

def level (P : Potential l M) (x : Site (fine l M)) (u : Row M) :=
  fun i => MatrixData.pairing (P x i) u

def args (B : Branch l M β τ F) (P : Potential l M) (e : Edge l M) (u : Row M) :=
  triple (level P e.1 u) (fill (selected B (feed u)) e) (level P (Torus.step e.1 e.2) u)

def pad (V : Displacement l M) (e : Edge l M) (k : Axis) : OutputSeries M :=
  if h : Slice.marked l M e then 0 else V (⟨e,h⟩,k)

def pieces (P : Potential l M) (V : Displacement l M) (δ : ℝ) (e : Edge l M) :=
  triple (fun k => δ • asSeries M (P e.1 k)) (pad V e)
    (fun k => δ • asSeries M (P (Torus.step e.1 e.2) k))

lemma pad_cost (hr : 0 ≤ r) (ha : 0 < a) (v : Initial hr a δ B Y)
    (e : Edge l M) (k : Axis) : cost (weight hr e.1) (pad Y e k) ≤ a := by
  unfold pad
  split
  · rw [zeroCost]; exact ha.le
  next h => exact v.1 (⟨e,h⟩,k)

lemma pairing_scale (x : ℝ) (v u : Row M) :
    MatrixData.pairing v (x • u) = x * MatrixData.pairing v u := by
  simp only [MatrixData.pairing,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma pieces_read (hr : 0 ≤ r) (v : Initial hr a δ B Y) (P : Potential l M) :
    ∀ᶠ u in 𝓝 (0 : Row M), ∀ e j,
      evaluateReal (pieces P Y δ e j) u = (args B P e (δ • u) j : ℂ) := by
  filter_upwards [Propagation.boxes,v.2] with u hu t e j
  have q (w : Row M) : evaluateReal (δ • asSeries M w) u =
      (MatrixData.pairing w (δ • u) : ℂ) := by
    rw [eval_eq _ _ hu,map_smul,← eval_eq,linear_read w u hu,pairing_scale,
      Complex.real_smul,Complex.ofReal_mul]
  simp only [pieces,args,triple,level]
  split
  · exact q _
  split
  · rw [pad,fill]
    split
    · rw [eval_eq _ _ hu,map_zero,Pi.zero_apply,Complex.ofReal_zero]
    next h => exact t (⟨e,h⟩,j.2)
  exact q _

#print axioms pad_cost
#print axioms pairing_scale
#print axioms pieces_read

end YMCS.Descent.Chart
