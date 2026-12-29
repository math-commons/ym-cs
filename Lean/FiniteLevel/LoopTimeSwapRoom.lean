import LoopTimeSwapEnvelope
/-!
# A first-quarter support bound for all reflected tests out to twice the thermal length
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

namespace Swap
open LengthChange (Port rect)
open BoxControl (cut)
open InfiniteBox (large)
open Padding (Together)
open Chains (Chain Delay)
variable {a b r s t n m : ℕ}

open Corridor
variable (e : (u : Filter Index) ≤ tower)
variable (prep : Prepared (u : Filter Index) l μ Prod.fst Prod.snd)
variable (law : Law l μ u C Q₀ S)

include prep in
lemma space (z : Delay u) :
    ∀ᶠ i in (u : Filter Index), z.tick i + (1 + ((i.1:ℤ)+2)*Bath.step i.2) ≤ quarter i := by
  have d : Tendsto
      (fun i : Index => i.2.a * ((z.tick i + z.tick i + Bath.step i.2 * 4 + 2 : ℤ):ℝ))
      (u : Filter Index) (𝓝 ((↑(z.add z).date : ℝ)+1*4+0*2)) := by
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,mul_add,Delay.add,mul_assoc]
      using ((z.add z).limit.add ((Bath.step_limit prep.finer).mul_const 4)).add
        (prep.finer.mul_const 2)
  filter_upwards [Rectangle.reaches prep d] with i y
  have q : length i + length i = (6*i.1+2)*Bath.step i.2 :=
    (size i).symm.trans (period_count i.2 i.1)
  have g : 0 ≤ Bath.step i.2 := by unfold Bath.step;positivity
  rw [add_mul,mul_assoc] at q
  unfold quarter
  rw [add_mul]
  omega

include prep law e in
theorem long_bound (v : Local) : ∃ M : ℝ, 1 ≤ M ∧
    ∀ x : Chain u, x.final = v → ∀ᶠ i in (u : Filter Index),
      Envelope l (x.fn C l i) (Bath.step i.2) i.1 M := by
  obtain ⟨M,h,b⟩ := all_tapes e law v
  refine ⟨M,h,?_⟩
  rintro x rfl
  filter_upwards [b,space prep x.delay,x.valid,x.delay.nonneg] with i k y g s d p q
  rw [Chain.fn,tr_tr]
  have v₀ : Fits (x.tape i) (d+x.delay.tick i) := by
    intro j r
    have t := g j r
    exact ⟨by omega,t.2⟩
  exact k _ _ _ v₀ (by omega) (by omega)

end Swap
end Mixed

#print axioms Mixed.Swap.space
#print axioms Mixed.Swap.long_bound

end YMCS.Torus.WilsonLoop.Time
