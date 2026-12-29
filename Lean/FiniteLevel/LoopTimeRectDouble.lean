import LoopTimeRectConvex
/-!
# Rectangular estimate on a pair of distant clover clusters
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

namespace Rectangle
variable {i : Box} {f g : Obs i} {d k m h q : ℤ}

lemma opposite (f : Obs i) :
    twin (tr (length i) f) = tr (length i) (twin f) := by
  have y : tr (-length i) (flip f) = tr (length i) (flip f) := by
    rw [← tr_period (-length i),show -length i + (length i+length i) = length i by omega]
  rw [twin,flip_tr,y,twin,tr_mul]

lemma twin_flip (f : Obs i) : twin (flip f) = twin f := by
  rw [twin,twin,flip_flip,mul_comm]

lemma four (f : Obs i) (q : ℤ) :
    twin (tr (-q) (twin f)) = twin (tr (-q) f) *
      tr (length i) (twin (tr (q-length i) f)) := by
  rw [← opposite,tr_tr,show length i + (q-length i) = q by omega]
  conv_lhs =>
    arg 1
    rw [twin,tr_mul,← flip_tr]
  rw [twin_mul,twin_flip,mul_comm]

lemma paired (l : ℕ) (m : ℤ) (c : Continuous f) :
    sq l (tr (length i - m) (twin f)) = sq l (tr m (twin f)) := by
  have h : tr (length i - m) (twin f) = tr (length i) (tr (-m) (twin f)) := by
    rw [tr_tr,sub_eq_add_neg]
  rw [h,sq,opposite,value_shift _ _ (twin_cont (tr_cont _ (twin_cont c)))]
  have k : tr (-m) (twin f) = flip (tr m (twin f)) := by rw [flip_tr,flip_twin]
  rw [k,twin_flip]
  rfl

def Small (l : ℕ) (f : Obs i) (m : ℤ) (M : ℝ) : Prop :=
  (∀ t, m ≤ t → t ≤ length i - m → Safe (tr t (twin f))) ∧
    sq l (tr m (twin f)) ≤ M

variable {M : ℝ}

lemma Small.at_time (b : Small l f m M) (c : Continuous f)
    (a : Hot i) (p : m ≤ k) (s : k ≤ length i - m) :
    sq l (tr k (twin f)) ≤ M :=
  interpolated l a (twin_cont c) b.1 b.2 ((paired l m c).trans_le b.2) p s

theorem distant (a : Hot i) (cf : Continuous f) (cg : Continuous g)
    (b : Small l f m M) (r : Small l g m M)
    (p : m ≤ q) (s : q ≤ length i - m) :
    value l (twin f * tr (length i) (twin g)) ≤ M := by
  have x := bound_pair l a (b.1 _ p s)
    (r.1 (length i-q) (by omega) (by omega))
  rw [shift_mean _ _ _ (twin_cont cf) (twin_cont cg),flip_twin,
    show q + (length i - q) = length i by omega] at x
  linarith only [x,b.at_time cf a p s,r.at_time cg a (k:=length i-q) (by omega) (by omega)]

theorem opposite_estimate (a : Hot i) (c : Continuous f)
    (b : Small l (tr (-q) f) m M) (r : Small l (tr (q-length i) f) m M)
    (p : m ≤ q) (s : q ≤ length i - m) :
    sq l (tr (-q) (twin f)) ≤ M := by
  rw [sq,four]
  exact distant a (tr_cont _ c) (tr_cont _ c) b r p s


end Rectangle
end Mixed

#print axioms Mixed.Rectangle.opposite
#print axioms Mixed.Rectangle.twin_flip
#print axioms Mixed.Rectangle.four
#print axioms Mixed.Rectangle.paired
#print axioms Mixed.Rectangle.Small.at_time
#print axioms Mixed.Rectangle.distant
#print axioms Mixed.Rectangle.opposite_estimate

end YMCS.Torus.WilsonLoop.Time
