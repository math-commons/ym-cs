import LoopTimeRankTolls
/-!
# The short-period Gram matrix stays bounded for every finite history family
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

namespace Rank
open BoxControl (cut full arm)
open InfiniteBox (periods large sheet)
open Chains (Chain Delay)
variable {m n r d : ℕ}

variable (s : Scalar l r) (e : (u : Filter Index) ≤ tower)
    (b : Prepared (u : Filter Index) l μ Prod.fst Prod.snd)
variable (C : Family)

def smallGram (C : Family) (l : ℕ) (i : Index) (x y : Chain u) :=
  XJ.innerRP (beta 1 i.2.a) l (briefField C l i x) (briefField C l i y)

lemma continuous (x : Chain u) (l : ℕ) (i : Index) : Continuous (briefField C l i x) :=
  (read_cont _ _).mul (InfiniteBox.entry_cont ..)

include s e b

lemma small_bound (x : Chain u) : ∃ M : ℝ, ∀ᶠ i in (u : Filter Index),
    ∀ p : 0 < i.1, Rectangle.Safe (i:=thirdBox i p) (briefField C l i x) ∧
      (smallGram C l i x x).re ≤ M := by
  obtain ⟨_,M,_,t⟩ := frame s e b x.final
  refine ⟨M,?_⟩
  filter_upwards [t,x.valid,x.delay.nonneg,quarter_date b x.delay] with i a v d y p
  let D : ℕ → Spatial (thirdBox i p).shape := Swap.resize (cut i.2 (span i.1)) ∘ C i
  rw [smallGram,← brief_identity _ _ _ _ p]
  exact ⟨(a p).move_safe D v d (by have := y p; omega),
    (le_abs_self _).trans ((a p).link D v d (y p))⟩

lemma small_limit (x y : Chain u) : ∃ z, Tendsto (fun i => smallGram C l i x y) u (𝓝 z) := by
  obtain ⟨B,h⟩ := small_bound s e b C x
  obtain ⟨D,k⟩ := small_bound s e b C y
  refine bounded_limit (U:=u) (B:=Real.sqrt (B*D)) ?_
  filter_upwards [h,k,b.larger.eventually (eventually_gt_atTop 0)] with i v t p
  let F : Fin 2 → Rectangle.Obs (thirdBox i p) := ![briefField C l i x, briefField C l i y]
  have c : ∀ j, Rectangle.Safe (F j) := by
    intro j;fin_cases j
    · exact (v p).1
    · exact (t p).1
  have g := XJ.form (thirdBox i p).split (InfiniteBox.held i.2) l F c
  have w : 0 ≤ (smallGram C l i y y).re :=
    (Complex.nonneg_iff.mp (LinkRP.diag_pos g 1)).1
  have j : 0 ≤ (smallGram C l i x x).re :=
    (Complex.nonneg_iff.mp (LinkRP.diag_pos g 0)).1
  apply Real.le_sqrt_of_sq_le
  exact (LinkRP.schwarz g 0 1).trans (mul_le_mul (v p).2 (t p).2 w (j.trans (v p).2))

end Rank
end Mixed

#print axioms Mixed.Rank.continuous
#print axioms Mixed.Rank.small_bound
#print axioms Mixed.Rank.small_limit

end YMCS.Torus.WilsonLoop.Time
