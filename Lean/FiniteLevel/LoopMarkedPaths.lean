import LoopMarkedCommutant
import LoopHolonomy

/-!
# Signed scalar projection of every open or closed word in the actual displaced field
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball
open YMCS.Triple YMCS.Torus.Vacuum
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
open LatticePaths

omit [Fintype ι] in
lemma covariant_center {F : (ι → T) → Block} (e : Covariant r F) :
    Covariant r (fun X => F X - 1) := by
  intro g a X h
  dsimp only
  rw [e g a X h,mul_sub,sub_mul,mul_one,YMCS.Torus.mul_inv]

include mv

lemma covariant_path (W : CoreForm E t 0)
    (x : Site (fine l M)) (w : List Dir) :
    Covariant (δ/ε) (fun X => ((links (displaced W ε X)).along x w).val) := by
  intro g _ X _
  dsimp only
  rw [moved mv,rotated_word]
  rfl

lemma covariant_loop (W : CoreForm E t 0) (C : Contour (fine l M)) :
    Covariant (δ/ε) (fun X => (C.hol (displaced W ε X)).val - 1) :=
  covariant_center (covariant_path mv W C.point C.word)

include adm

theorem path_scalar (src : ExactSource s E t b ε δ G)
    (W : CoreForm E t 0) (x : Site (fine l M)) (w : List Dir) :
    let F := fun X => ((links (displaced W ε X)).along x w).val - 1
    let B := average (δ/ε) (signedPacket W G ε (δ/ε)) F
    B = (B.trace/2) • (1:Block) :=
  signed_scalar mv adm src W (covariant_center (covariant_path mv W x w))

#print axioms covariant_center
#print axioms covariant_path
#print axioms covariant_loop
#print axioms path_scalar
end YMCS.Torus.WilsonLoop.Marked.Ball

