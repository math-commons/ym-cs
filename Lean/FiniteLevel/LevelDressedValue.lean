import LevelDressedFactors
/-!
# Identifying the exponent on the actual cutoff product
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology ContDiff
namespace YMCS.Level.PureGuard
namespace Dressed
open YMCS.Torus YMCS.Torus.Vacuum Slice
open Cells Schur.Estimate YMCS.LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series YMCS.Degrees YMCS.RootCount
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
variable {l : ℕ+} {M : Shape} {m H : ℝ} {t δ C : ℝ}
    {s : Scale l m H} {G : RootIndex l M → HighSeries l M}
variable {V : Field M} {U : Field (fine l M)} {τ β : ℝ}
    {F : Space2 l M → ℝ} {W : Form F}
    {L : Origin l M → HighSeries l M} {D : Site (fine l M) → HighSeries l M}
variable {ε J : ℝ} {n : ℕ}
open YMCS.HighForm.Series YMCS.MeanSeries YMCS.SpatialCost YMCS.RowSubstitution WilsonFree
open Slice.Continuation
variable {α B z r ρ : ℝ}
open ScoreRows ScoreRows.Propagation Assembly YMCS.SeriesGradient YMCS.ClassicalTail
variable {η y h : ℝ} {R : Dens (fine l M)} {hr : 0 ≤ r}
variable {A : Field (fine l M) → ℝ} {Z : Form (Slice.bare l M 1 A V U)}
  {Y : Field (fine l M) → ℂ} {d : ℝ}
open Weighted
variable {C₁ K : ℝ} {i : ℕ}
open Schur.Window Schur.Window.Density
variable {I : Comparison.Laws (fine l M)} {ht : 0 < t} {A₀ : Field (fine l M) → ℝ}
open Vertex
theorem factors (a : Heavy s Z C L) (b : Light s Z K β I D) (v : Bound s Z)
    (p : 0 < t) (scale : OutputUnits β l t) (u : Slot l M → ℝ) (f : ∀ j, |u j| ≤ 1) :
    varying Z I.a t (sourceX (scaleHigh s) t u) =
      Complex.exp (((Slice.test (classical L) t u f).re:ℂ) +
        Slice.test (lightPart s Z D) t u f) := by
  have shift : offset Z t (sourceX (scaleHigh s) t u) = offset Z (scaleHigh s) (wave u) := by
    rw [sourceX,offset_scale,Slice.offset,Slice.offset,smul_smul,div_mul_cancel₀ _ p.ne']
  rw [Complex.exp_add,real_factor u f a p scale]
  simp only [Slice.test,Fintype.sum_sum_type,lightPart,surplus,Sum.elim_inl,Sum.elim_inr,
    pow_zero,Complex.ofReal_one,inv_one,one_mul,map_zero,mul_zero,sum_const_zero,zero_add,
    Complex.exp_add,haar_factor u f v (allowed_pos s).le le_rfl]
  have q := b.ratio u f
  simp only [shifted] at q ⊢
  simp only [varying,shift,q]
  simp only [scaleHigh,Complex.ofReal_mul]
  ring_nf

def logAt (s : Scale l m H) (t δ : ℝ) (Z : Form F) (L : Origin l M → HighSeries l M)
    (D : Site (fine l M) → HighSeries l M) (X : Modes l M) :=
  ((value s t δ (classical L) X).re:ℂ) + value s t δ (lightPart s Z D) X

theorem value_at (ht₀ : 0 < t) (hd : 0 < δ) (cut : 5*δ ≤ highRadius s)
    (a : Heavy s Z C L) (b : Light s Z K β I D) (v : Bound s Z)
    (scale : OutputUnits β l t) (X : Modes l M)
    (hx : X ∈ Comparison.Window.balls l M (δ/t)) :
    varying Z I.a t X = Complex.exp (Dressed.logAt s t δ Z L D X) := by
  have q := factors a b v ht₀ scale (arg s t X) (small ht₀ hd cut hx)
  rw [scaleHigh,back s ht₀] at q
  rw [q,Dressed.logAt,Vertex.read ht₀ hd cut (bulk_row a) X hx,
    Vertex.read ht₀ hd cut (fee_row b v) X hx]

#print axioms value_at

end Dressed

end YMCS.Level.PureGuard
