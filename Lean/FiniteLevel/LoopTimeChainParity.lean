import LoopTimeChainDefect
/-!
# Site and link positivity cover every translation by a nonnegative number of ticks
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

namespace Mixed
open Bath
open InfiniteBox (StateWord Plan Coordinates entry lattice doubled)
open ThermalBound (Scalar)
variable {C : Family} {l : ℕ} {μ : ℝ} {u : Ultrafilter Index} {Q₀ : ProbabilityMeasure TraceBox}

namespace Chains
open Corridor

variable {i : Index} {f g : Obs i}

lemma site_shift (l : ℕ) (m d : ℤ) (p : Continuous f) (s : Continuous g) :
    site l i (tr m f) (tr d g) = site l i f (tr (m+d) g) := by
  change expectation _ _ (flip (tr m f) * tr d g) = _
  have h : expectation (beta 1 i.2.a) l (tr m (flip (tr m f) * tr d g)) =
      expectation (beta 1 i.2.a) l (flip (tr m f) * tr d g) :=
    stationary _ _ _ ((flip_cont (tr_cont m p)).mul (tr_cont d s))
  rw [← h,flip_tr,tr_mul,tr_tr,tr_tr,add_neg_cancel,tr_zero]
  rfl

lemma site_link (l : ℕ) (p : Continuous f) (s : Continuous g) :
    site l i f (tr 1 g) = finite l i f g := by
  rw [site_right _ _ p (tr_cont _ s)]
  have h : (fun U => tr 1 g (shiftBy (-1) U)) = tr (-1) (tr 1 g) := by
    funext U
    simp only [tr,Int.cast_neg,Int.cast_one]
  rw [h,tr_tr,neg_add_cancel,tr_zero]

lemma link_shift (l : ℕ) (m : ℤ) (p : Continuous f) (s : Continuous g) :
    finite l i (tr m f) (tr m g) = site l i f (tr (m+(1+m)) g) := by
  rw [← site_link _ (tr_cont _ p) (tr_cont _ s),tr_tr,site_shift _ _ _ p s]

variable {ι : Type} [Fintype ι]

lemma delayed (l : ℕ) (F : ι → Obs i) (d : ℤ) (a : Hot i)
    (c : ∀ j, Continuous (F j)) (h : ∀ j, Safe (tr (d/2) (F j))) :
    LinkRP.formPositive (fun x y => site l i (F y) (tr d (F x))) := by
  rcases show d = d/2+d/2 ∨ d = d/2+(1+d/2) by omega with p|p
  · have b := site_positive (l:=l) a (fun j => tr (d/2) (F j)) h
    simp_rw [fun y x => site_shift l (d/2) (d/2) (c y) (c x),← p] at b
    exact b
  have b := XJ.form (split i) (InfiniteBox.held i.2) l (fun j => tr (d/2) (F j)) h
  change LinkRP.formPositive (fun x y => finite l i (tr (d/2) (F y)) (tr (d/2) (F x))) at b
  simp_rw [fun y x => link_shift l (d/2) (c y) (c x),← p] at b
  exact b


variable (e : (u : Filter Index) ≤ tower) (a : Law l μ u C Q₀ S)
include e a

lemma halfway (x : Chain u) (s : Delay u) :
    ∀ᶠ i in (u : Filter Index), Safe (tr (s.tick i/2) (x.fn C l i)) := by
  obtain ⟨_,_,b⟩ := all_tapes e a x.final
  filter_upwards [b,x.valid,x.delay.nonneg,s.nonneg,
    fits_quarter a.timed.grows ((s.add x.delay).at_time C)] with i p q d t y
  rw [Chain.fn,tr_tr]
  change s.tick i + x.delay.tick i ≤ _ at y
  have r : Fits (x.tape i) (s.tick i/2+x.delay.tick i) := by
    intro j m
    have v := q j m
    exact ⟨by omega,v.2⟩
  exact (p _ _ _ r (by omega) (by omega)).1

lemma positivity (R : Kernel l u C) (s : Delay u) (v : ι → Chain u) :
    LinkRP.formPositive (fun x y => R.val (v y) (push s (v x))) := by
  refine Grid.closed_form (A:=fun i x y => observed C l i (v y) (push s (v x)))
    ?_ (fun _ _ => R.limit _ _)
  filter_upwards [a.timed.grows.thermal,eventually_all.mpr fun j => halfway e a (v j) s]
    with i h p
  simp only [push,observed,Chain.shift_fn]
  exact delayed l (fun j => (v j).fn C l i) _ h (fun j => (v j).continuous _ _ _) p

end Chains
end Mixed

#print axioms Mixed.Chains.site_shift
#print axioms Mixed.Chains.site_link
#print axioms Mixed.Chains.link_shift
#print axioms Mixed.Chains.delayed
#print axioms Mixed.Chains.halfway
#print axioms Mixed.Chains.positivity

end YMCS.Torus.WilsonLoop.Time
