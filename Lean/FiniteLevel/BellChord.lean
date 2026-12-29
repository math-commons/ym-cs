import FacetConvex
import PhysicalMoments
/-!
# The centered partition function on the real axis and a symmetric chord
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Mirror.Perturb Halving
namespace Physical
variable {I : Type} {lmt : Filter I} {W U : I → Shape} {b g : I → ℝ} {L H : Period}
variable {t : ℝ} {z : ℂ} {d : ℕ}

namespace Bell
variable {R h s a w : ℝ}

def excess (N : Shape) (k : ℤ) (β x : ℝ) :=
  value N k x - value N k β - (x-β)*Stencil.slope N k β

def chord (N : Shape) (k : ℤ) (β h : ℝ) :=
  value N k (β+h)+value N k (β-h)-2*value N k β

lemma chord_eq (N : Shape) (k : ℤ) (β h : ℝ) :
    chord N k β h = excess N k β (β+h)+excess N k β (β-h) := by
  unfold chord excess
  ring

lemma excess_nn (u : EvenBox N) (k : ℤ) (p : 0 ≤ β) (a : 0 ≤ x) :
    0 ≤ excess N k β x := by
  have e := Facet.convex u k
  have g := Stencil.logarithmic N k p
  unfold excess value
  rcases lt_trichotomy β x with t|t|t
  · have q := e.le_slope_of_hasDerivAt p a t g
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr t)] at q
    linarith
  · simp [t]
  have q := e.slope_le_of_hasDerivAt a p t g
  rw [slope_def_field,div_le_iff₀ (sub_pos.mpr t)] at q
  linarith

lemma excess_convex (u : EvenBox N) (k : ℤ) (β : ℝ) :
    ConvexOn ℝ (Set.Ici 0) (excess N k β) := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy a b ha hb e
  have v := (Facet.convex u k).2 hx hy ha hb e
  simp only [smul_eq_mul,excess,value] at *
  linarith only [v,congrArg (fun z : ℝ => z*log (Z N β k).re) e,
    congrArg (fun z : ℝ => z*β*Stencil.slope N k β) e]

lemma excess_upper (u : EvenBox N) (k : ℤ) (b : 0 ≤ β-h) (g : 0 ≤ h) (j : |x| ≤ h) :
    excess N k β (β-x) ≤ chord N k β h := by
  have p : 0 ≤ β := by linarith
  have v := add_nonneg p g
  have z : β-x ∈ _root_.segment ℝ (β-h) (β+h) := by
    rw [segment_eq_Icc (by linarith : β-h ≤ β+h)]
    constructor <;> linarith [(abs_le.mp j).1,(abs_le.mp j).2]
  rw [chord_eq]
  exact ((excess_convex u k β).le_on_segment b v z).trans
    (max_le (le_add_of_nonneg_left (excess_nn u k p v))
      (le_add_of_nonneg_right (excess_nn u k p b)))

#print axioms chord_eq
#print axioms excess_nn
#print axioms excess_convex
#print axioms excess_upper
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
