import WilsonSpacePlaceDirections
/-!
# Only the moving insertion needs small displacement cost
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Bridge Time

variable {N : ℕ → Shape} {b : ℕ → ℝ} {k : ℕ} {a : ℕ → ℕ}
    {t θ : ℝ} {x : ℕ → ℤ}

variable {v w : ∀ i, Plane.Base (N i)} {Y : ∀ i, Spatial (N i)}
    (d : OpenData N b k (fun i => boxSquare (N i) (a i)) θ atTop)
    (y : OpenData N b k Y θ atTop)


def triple {N : Shape} (a : ℕ) (v w : Plane.Base N) (Y : Spatial N) : ℕ → Spatial N
  | 0 => atPlace v a
  | 1 => atPlace w a
  | _ => Y

lemma sep_atPlace (v w : ∀ i, Plane.Base (N i)) (Y : ∀ i, Spatial (N i)) (i : ℕ) (u : ℤ) :
    sep N b k (fun j => triple (a j) (v j) (w j) (Y j)) 0 1 i u =
      2 * loss (spatial (N:=N i) (b i) k (a i) u) (v i - w i) := by
  simp only [sep,mix,triple,displacement,sub_self,loss,spatial,Complex.sub_re,Complex.one_re]
  ring

include d y

lemma triple_data (v w : ∀ i, Plane.Base (N i)) :
    MixedData N b k (fun i => triple (a i) (v i) (w i) (Y i)) θ atTop := by
  rintro (_|_|p)
  · exact d.placed v
  · exact d.placed w
  exact y

theorem change_position (lt : θ < 1) (h : t ∈ Set.Ioo (0:ℝ) 1)
    (z : Near (span N) atTop x t)
    (m : Tendsto (fun i => loss (antipodal N b k a i) (v i-w i)) atTop (𝓝 0)) :
    Tendsto (fun i => across (b i) k (atPlace (v i) (a i)) (Y i) (x i) -
      across (b i) k (atPlace (w i) (a i)) (Y i) (x i)) atTop (𝓝 0) := by
  refine read_swap_both (triple_data d y v w) lt h z (y:=middle N) (d.prices.samples _)
    (p:=0) (q:=1) (a:=2) (c:=2) ?_ ?_
  · simp_rw [sep_atPlace]
    have w₀ := m.const_mul 2
    rw [mul_zero] at w₀
    exact w₀
  · refine tendsto_const_nhds.congr (fun _ => ?_)
    unfold sep
    ring

#print axioms sep_atPlace
#print axioms triple_data
#print axioms change_position
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
