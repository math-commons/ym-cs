import LoopTimeTileDistance
/-!
# Rectangular splices of area little-o of beta have vanishing mean-square trace change
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Tile
open Bar (trace bound cycle peel)
variable {i j k : Axis} {c : Cut N} {m n l s : ℕ} {β : ℝ}

variable {I : Type} {G : Grid I} {f : Filter I} {x : ∀ i, Plane.Base (G.box i)}
variable {a b : I → ℕ} {r t : ℕ} {Q : ProbabilityMeasure TraceBox}

def Nearby (G : Grid I) (f : Filter I) (r t : ℕ) :=
  ∃ (x : ∀ i, Plane.Base (G.box i)) (a b : I → ℕ), Small G f a b ∧
    ∀ᶠ i in f, ∀ U, ‖(G.loops i r).value U - (G.loops i t).value U‖^2 ≤
      2 * (1 - ((Spatial.box (x i) (a i) (b i)).value U).re)

lemma nearby_splice (h : Small G f a b)
    (p : ∀ᶠ i in f, ∃ (v w : List Dir) (g : (G.loops i t).word = v ++ w)
      (e : (links (1 : Field (G.box i))).endAt (G.loops i t).point v =
        (Spatial.box (x i) (a i) (b i)).point), (G.loops i r).toContour =
          (G.loops i t).splice (Spatial.box (x i) (a i) (b i)).toContour g e) :
    Nearby G f r t := by
  refine ⟨x,a,b,h,?_⟩
  filter_upwards [p] with i q U
  obtain ⟨v,w,g,e,y⟩ := q
  rw [y]
  exact Contour.splice_bound _ _ _ _ U

lemma nearby_relative (h : Small G f a b)
    (p : ∀ᶠ i in f, ∀ U, (Spatial.box (x i) (a i) (b i)).hol U =
      (G.loops i r).hol U * ((G.loops i t).hol U)⁻¹) :
    Nearby G f r t :=
  ⟨x,a,b,h,p.mono fun _ q U => trace_difference _ _ _ U (q U)⟩

theorem distance_zero (d : G.Grows f) (p : G.Spacing f) (l : ℕ) (z : Nearby G f r t) :
    Tendsto (fun i => expectation (G.beta i) l (distSq (G.loops i r) (G.loops i t))) f (𝓝 0) := by
  obtain ⟨x,a,b,h,q⟩ := z
  have k := (tendsto_iff_norm_sub_tendsto_zero.mp (narrow_limit d p h l x)).const_mul 2
  rw [mul_zero] at k
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ k
  filter_upwards [q,d.even,d.thermal] with i y u v
  exact distance_bound u v l _ _ _ y

end Tile

#print axioms Tile.nearby_splice
#print axioms Tile.nearby_relative
#print axioms Tile.distance_zero

end YMCS.Torus.WilsonLoop.Time
