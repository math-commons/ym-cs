import LevelSlopeWords
import LevelVertexPair
/-!
# A first derivative bound for the physical exponent
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Slope
open YMCS.Torus YMCS.Torus.Vacuum Slice
open Cells Schur.Estimate YMCS.LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series YMCS.Degrees YMCS.RootCount
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
variable {l : ℕ+} {M : Shape} {m H : ℝ} {t δ C : ℝ}
    {s : Scale l m H} {G : RootIndex l M → HighSeries l M} {q : ℕ}
variable {V : Field M} {U : Field (fine l M)} {τ β : ℝ}
    {W : Form (Slice.bare l M τ energy V U)} {k : ℤ}
    {L : Origin l M → HighSeries l M} {D : Site (fine l M) → HighSeries l M}
variable {ε J : ℝ} {n : ℕ}
open Vertex

lemma classical_one (L : Origin l M → HighSeries l M) (a : Label l M)
    (n : (words l M).d a = 1) : c s t δ (classical L) a = 0 := by
  change deg a.val.2 = 1 at n
  suffices e : entry a.val.2 (classical L a.val.1) = 0 by rw [Vertex.c,e,smul_zero]
  generalize a.val.1 = i
  cases i with
  | inl i =>
    simp only [classical,Sum.elim_inl,AbsoluteSeries.scale,
      low_zero 3 _ (by omega : deg a.val.2 < 3),smul_zero]
  | inr i => exact zero_entry _

theorem vertices {b d : ℝ} (ht : 0 < t) (hd : 0 < δ) (cut : 5*δ ≤ highRadius s)
    (a : Anchored s C (classical L)) (v : Fixed G 0) (w : Anchored s d G)
    (he : 0 < ε) (hz : 0 ≤ b) (h₁ : b ≤ ε/4)
    (classical₀ : price s t δ 2 * supportPrice s C ≤ ε/4*(δ/t)^2)
    (other : price s t δ 0 * supportPrice s d ≤ b*(δ/t)^2) :
    Quantity.Linear ε (δ/t) (2*b*(δ/t)) (fun X =>
      ((value s t δ (classical L) X).re:ℂ) + value s t δ G X) := by
  have y : Group.Paid (words l M) (c s t δ (classical L)) (ε/4*(δ/t)^2) :=
    fun F i => (pays ht hd cut (Vertex.heavy L) a F i).trans classical₀
  have z : Group.Paid (words l M) (c s t δ G) (b*(δ/t)^2) :=
    fun F i => (pays ht hd cut v w F i).trans other
  exact merge (div_pos hd ht) (heavy y (by positivity) (div_pos hd ht) (classical_one L)
    (Complex.ofRealCLM.comp Complex.reCLM) (fun u => by simpa using Complex.abs_re_le_norm u))
      (light z hz (div_pos hd ht)) (by linarith)

#print axioms classical_one
#print axioms vertices

end Slope

end YMCS.Level.PureGuard
