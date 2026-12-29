import LevelVertexTrue
/-!
# Separate budgets for the real and phase parts of the physical logarithm
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Vertex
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
theorem pair (ht : 0 < t) (hd : 0 < δ) (cut : 5*δ ≤ highRadius s)
    (a : Expansion s W τ (allowed s) V U L)
    (b : Relative W s U n (allowed s) D) (w : Controls m H W)
    (he : 0 < ε) (hz : 0 ≤ J*n/β) (h₁ : J*n/β ≤ ε/4)
    (classical₀ : price s t δ 2 * supportPrice s (classPrice s τ) ≤ ε/4*(δ/t)^2)
    (other : price s t δ 0 * supportPrice s (lightPrice s n) ≤ J*n/β*(δ/t)^2) :
    Source.Pair ε J β n (δ/t) (logAt s t δ W L D) := by
  have p := (parts ht hd cut (heavy L) (class_row a) (by positivity : 0 ≤ ε/4)
    classical₀).1
  have v := parts ht hd cut (airy s W D) (light_row b w) hz other
  have z := Source.Represents.mix 1 (div_pos hd ht) p v.1
    (by rw [norm_one]; linarith : ε/4 + ‖(1:ℂ)‖*(J*n/β) ≤ ε/2)
  constructor
  · simpa only [logAt,Complex.add_re,Complex.ofReal_re,Complex.ofReal_add,one_mul] using z
  · simpa only [logAt,Complex.add_im,Complex.ofReal_im,zero_add] using v.2

#print axioms pair

end Vertex

end YMCS.Level.PureGuard
