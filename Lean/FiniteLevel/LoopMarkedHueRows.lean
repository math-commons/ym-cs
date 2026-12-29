import LoopMarkedHueResponse
/-!
# Color projection preserves linear potentials and their weighted bounds
-/
set_option autoImplicit false
open Filter Topology Finset
open scoped Classical ContDiff
noncomputable section
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Hue
open YMCS.Descent YMCS.Descent.First YMCS.Descent.Stokes
open YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Combined Combined.Axial
open Schur.Estimate LatticePaths Prediction Germ Stationary
open ScoreRows ScoreRows.Propagation
open Assembly.Smoothing Assembly.Smoothing.MatrixData
open YMCS.AnalyticHistory YMCS.AnalyticHistory.Powers
open YMCS.Ward.Path YMCS.SpatialCost
open YMCS.Marked.XJ.Match.Compatible YMCS.Marked.XJ.Match.Compatible.LocalLift
variable {l : ℕ+} {M : Shape} {β τ r c : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) (old : Solved τ (fine l M) β C A) (ht : 0 < τ)
    {P : Potential l M} {S : EdgeRows l M} (rep : Representative B P S r c)
    {k : ℤ} {p : Setup l τ k} {H : ℝ}

def singleChannel (j : Axis) (w : Row M) : Row M :=
  fun i => if i.2 = j then w (i.1,0) else 0

lemma channel_pairing (j : Axis) (w u : Row M) :
    MatrixData.pairing (singleChannel j w) u = MatrixData.pairing w (selectColor j u) := by
  simp [MatrixData.pairing,Fintype.sum_prod_type,singleChannel,selectColor,ite_mul,mul_ite]

lemma channel_weight {α : Type} [Fintype α] (f : α → ℝ) (w : α × Axis → ℝ)
    (p : ∀ e, 0 ≤ f e) (j : Axis) :
    ∑ i : α × Axis, f i.1 * |if i.2 = j then w (i.1,0) else 0| ≤
    ∑ i : α × Axis, f i.1 * |w i| := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_le_sum fun e _ => ?_
  simpa [apply_ite abs,mul_ite] using
    (single_le_sum (f := fun k : Axis => f e * |w (e,k)|)
      (fun k _ => mul_nonneg (p e) (abs_nonneg _)) (mem_univ 0))

lemma channel_mass (j : Axis) (w : Row M) (x : Site (fine l M)) :
    MatrixData.mass l r x (singleChannel j w) ≤ MatrixData.mass l r x w :=
  channel_weight (fun e => Real.exp (r * dist (scaledSite l x) (rawMark l M (e,0)))) w
    (fun _ => (Real.exp_pos _).le) j

def gaugeCopy (P : Potential l M) : Potential l M := fun x j => singleChannel j (P x 0)
def edgeCopy (S : EdgeRows l M) : EdgeRows l M := fun e j => singleChannel j (S e 0)

include old ht rep in
theorem channel_rep :
    Representative B (gaugeCopy P) (edgeCopy S) r c := by
  refine ⟨?_,fun i j => (channel_mass j _ _).trans (rep.row i 0),?_⟩
  · intro y j
    funext i
    simp [gaugeCopy,singleChannel,rep.corner]
  intro i j u
  rw [edgeCopy,gaugeCopy,gaugeCopy,channel_pairing,channel_pairing,channel_pairing,
    rep.identity,monochrome B old ht]

#print axioms channel_pairing
#print axioms channel_weight
#print axioms channel_mass
#print axioms channel_rep
end YMCS.Torus.WilsonLoop.Marked.Ball.Hue
