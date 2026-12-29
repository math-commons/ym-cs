import BellMargin
/-!
# A curvature ceiling throughout the interval around the chosen point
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

lemma from_ceiling (a : EvenBox N) (k : ℤ) (e : 0 < h) (p : 0 < x-h)
    (j : ∀ t ∈ Set.Icc (x-h) (x+h), fluctuation N k t ≤ C) :
    chord N k x h ≤ 2*C*h^2 := by
  obtain ⟨t,y,z⟩ := exists_hasDerivAt_eq_slope (Stencil.slope N k) (fluctuation N k)
    (show x-h < x+h by linarith)
    (fun t d => (slope_derivative N k (p.trans_le d.1)).continuousAt.continuousWithinAt)
    (fun t d => slope_derivative N k (p.trans d.1))
  have l := excess_nn a k p.le (show 0 ≤ x by linarith)
  have r := excess_nn a k (show 0 ≤ x+h by linarith) (show 0 ≤ x by linarith)
  have v := (eq_div_iff (by linarith : x+h-(x-h) ≠ 0)).mp z
  have b := j t (Set.Ioo_subset_Icc_self y)
  unfold chord
  unfold excess at l r
  linarith only [l,r,congrArg (fun u : ℝ => u*h) v,mul_le_mul_of_nonneg_right b (sq_nonneg h)]

lemma Summit.near (m : Summit N k β D x) (g : h ≤ margin β (spanFactor k D) x/2)
    (j : t ∈ Set.Icc (x-h) (x+h)) :
    t ∈ Set.Icc (β/2) (β*spanFactor k D+β) ∧
    margin β (spanFactor k D) x / 2 ≤ margin β (spanFactor k D) t := by
  have l := m.positive.1
  have a : margin β (spanFactor k D) x ≤ x-β/2 := min_le_left _ _
  have b : margin β (spanFactor k D) x ≤ β*spanFactor k D+β-x := min_le_right _ _
  refine ⟨⟨?_,?_⟩,le_min ?_ ?_⟩ <;> linarith only [a,b,j.1,j.2,l,g]

lemma Summit.ceiling (m : Summit N k β D x) (g : h ≤ margin β (spanFactor k D) x/2)
    (j : t ∈ Set.Icc (x-h) (x+h)) :
    fluctuation N k t ≤ 4*fluctuation N k x := by
  obtain ⟨a,l⟩ := m.near g j
  have p := half_pos m.positive.1
  have f := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.le l 2)
    (Facet.variance_nn m.even k ((half_pos m.base).trans_le a.1).le)
  apply le_of_mul_le_mul_left _ (pow_pos p 2)
  linarith only [f,isMaxOn_iff.mp m.high t a]

theorem Summit.chord_bound (m : Summit N k β D x) (e : 0 < h)
    (g : h ≤ margin β (spanFactor k D) x/2) :
    chord N k x h ≤ 8*fluctuation N k x*h^2 := by
  have a := m.near (t:=x-h) g ⟨le_rfl,by linarith⟩
  exact (from_ceiling m.even k e ((half_pos m.base).trans_le a.1.1)
    (fun _ j => m.ceiling g j)).trans_eq (by ring)

#print axioms from_ceiling
#print axioms Summit.near
#print axioms Summit.ceiling
#print axioms Summit.chord_bound
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
