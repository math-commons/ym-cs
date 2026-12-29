import LoopTimeRankSmall
/-!
# Selection of a light linear combination at each mesh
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

variable (W : Fin m → Chain u) {δ : ℝ}

def smallForm (C : Family) (l : ℕ) (W : Fin m → Chain u) (i : Index) :=
  InfiniteBox.quad (fun x y => smallGram C l i (W x) (W y))

def wideForm (C : Family) (l : ℕ) (W : Fin m → Chain u) (i : Index) :=
  InfiniteBox.quad (gram (beta 1 i.2.a) l
    (fun j => Corridor.tr (front i) ((W j).fn C l i)))

include e b in
theorem choose (q : 0 < m) (y : 0 < δ) :
    ∀ᶠ i in (u : Filter Index), ∃ z : Fin m → ℂ, ‖z‖ = 1 ∧ room l m δ i * wideForm C l W i z ≤
      leak l m δ i * smallForm C l W i z := by
  filter_upwards [eventually_all.mpr (fun j => strip_pair e b C (W j))] with i p
  have h := cut_rank (InfiniteBox.held i.2) y q l (edges i) (triple i)
    (fun j => strip C l i (W j)) (fun j => briefField C l i (W j))
    (fun j => Corridor.tr (front i) ((W j).fn C l i))
    (fun j => strip_cont C l i (W j)) (fun j => continuous C (W j) l i)
    (fun j => Corridor.tr_cont _ ((W j).continuous C l i)) p
  unfold room leak toll₁ toll₂
  simp only [Padding.toll,Nat.add_sub_cancel_left,
    show large i.1 - span i.1 = span i.1 + span i.1 by unfold large span;omega]
  exact h

include s e b in
lemma bounded_small {Z : Index → Fin m → ℂ} {z : Fin m → ℂ}
    (t : Tendsto Z (u : Filter Index) (𝓝 z)) :
    ∃ M, Tendsto (fun i => smallForm C l W i (Z i)) (u : Filter Index) (𝓝 M) := by
  choose A g using fun j k => small_limit s e b C (W j) (W k)
  exact ⟨InfiniteBox.quad A z,InfiniteBox.quad_limit t g⟩

end Rank
end Mixed

#print axioms Mixed.Rank.choose
#print axioms Mixed.Rank.bounded_small

end YMCS.Torus.WilsonLoop.Time
