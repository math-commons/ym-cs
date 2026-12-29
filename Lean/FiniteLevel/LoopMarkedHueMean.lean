import LoopMarkedHuePacket
/-!
# Equivariance of signed integrals including arbitrary reflected open observables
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
open Matrix Comparison Stable YMCS.MeanSeries
variable {t b ε δ ξ : ℝ} {m H₀ R K : ℝ} {s₀ s : Scale l m H₀}
    {A₀ : Field (fine l M) → ℝ} {E₀ : Branch l M β τ A₀} {E : Branch l M β τ A}
    {W₀ : Comparison.Window l M} (mv : Move s₀ s R K t b ε δ E₀ E W₀)
variable (g : SU) {u : Row M} (hu : ‖u‖ ≤ b) (hg : ‖spinRow g u‖ ≤ b)
   (W : CoreForm E t u) (V : CoreForm E t (spinRow g u))
open MeasureTheory
variable {G : Field (fine l M) → ℂ} (adm : Slice.Admitted G)
open YMCS.Triple
variable (he : 0 < ε) (d : 0 < δ)

include g he d in
theorem spin_response (D D' F F' : Modes l M → ℂ)
    (ident : ∀ X, D' (act g X) = D X)
    (test : ∀ X, F' (act g X) = F X) :
    partition (δ/ε) D' = partition (δ/ε) D ∧
      Marked.response (δ/ε) D' F' = Marked.response (δ/ε) D F := by
  have a := div_pos d he
  have b := (partition_act a g D').symm
  simp only [ident] at b
  refine ⟨b,?_⟩
  have z := (partition_act a g
    (fun Y => TiltProduct.law (product (Free l M) (δ/ε)) D' Y * F' Y)).symm
  unfold partition at b z
  simpa only [product,TiltProduct.law,ident,test,b,Marked.response] using z

def corrected (P : Potential l M) (u : Row M) (W : CoreForm E t u)
    (ε : ℝ) (X : Modes l M) :=
  rotate (fixedGauge (gaugeCopy P) t u) (displaced W ε X)

include mv hu hg adm he d in
theorem spin_observables (P : Potential l M) (D D' F F' : Field (fine l M) → ℂ)
    (ident : ∀ U, D' (rotate (fun _ => g) U) = D U)
    (test : ∀ U, F' (rotate (fun _ => g) U) = F U) :
    let w := corrected P u W ε
    let v := corrected P (spinRow g u) V ε
    let den := fun X => signedPacket W G ε (δ/ε) X * D (w X)
    let den' := fun X => signedPacket V G ε (δ/ε) X * D' (v X)
    partition (δ/ε) den' = partition (δ/ε) den ∧
      Marked.response (δ/ε) den' (F' ∘ v) = Marked.response (δ/ε) den (F ∘ w) := by
  apply spin_response g he d
  · intro X
    simp only [corrected,spin_packet mv g hu hg W V adm he,wired mv g hu hg W V,ident]
  intro X
  simp only [Function.comp_apply,corrected,wired mv g hu hg W V,test]

#print axioms spin_response
#print axioms spin_observables
end YMCS.Torus.WilsonLoop.Marked.Ball.Hue
