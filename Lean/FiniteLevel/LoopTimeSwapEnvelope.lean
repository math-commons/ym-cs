import LoopTimeSwapLate
/-!
# Bounds on a quarter period give a full interval of tilted Hankel tests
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
variable {i : Index} {f : Obs i} {h : ℤ} {M : ℝ}

def Envelope (l : ℕ) (f : Obs i) (h : ℤ) (n : ℕ) (M : ℝ) :=
  ∀ d : ℤ, 0 ≤ d → d ≤ 1+((n:ℤ)+2)*h → Safe (tr d f) ∧ sq l (tr d f) ≤ M

variable (temp : Hot i) (p : 0 ≤ h) (v : Envelope l f h n M)
include temp p v

lemma Envelope.small (j : ℕ) (q : j ≤ 2) : 0 ≤ window l h f j ∧ window l h f j ≤ M := by
  have b : 0 ≤ 1+(j:ℤ)*h := by positivity
  have k : 1+(j:ℤ)*h ≤ 1+((n:ℤ)+2)*h := by gcongr;omega
  have r := v 0 le_rfl (b.trans k)
  rw [tr_zero] at r
  have y := v (1+(j:ℤ)*h) b k
  have z := Chains.delayed l (fun _ : Unit => f) (1+(j:ℤ)*h) temp (fun _ => r.1.1)
    (fun _ => (v _ (by omega) (by omega)).1)
  refine ⟨(Complex.nonneg_iff.mp (LinkRP.diag_pos z ())).1,?_⟩
  have u₀ := bound_pair l temp r.1 y.1
  change value l (flip f * tr (1+j*h) f) ≤ M
  linarith only [r.2,y.2,u₀]

lemma Envelope.base : secondDifference (window l h f) 0 ≤ 2*M := by
  unfold secondDifference
  linarith only [(Envelope.small temp p v 0 (by decide)).2,
    (Envelope.small temp p v 1 (by decide)).1,(Envelope.small temp p v 2 le_rfl).2]

lemma Envelope.tilt (k : ℕ) (q : k+2 ≤ 2*n) (ρ : ℝ) :
    let r := secondDifference (window l h f)
    2 * ρ * r (k+1) ≤ ρ^2 * r k + r (k+2) := by
  have c := (v 0 le_rfl (by positivity)).1.1
  rw [tr_zero] at c
  let F : Fin 3 → Obs i := fun j => tr ((j.val:ℤ)*h) f
  have z (j : Fin 3) : Safe (tr ((1+k*h)/2) (F j)) := by
    rw [show F j = tr ((j.val:ℤ)*h) f from rfl,tr_tr]
    have b : (k:ℤ)*h ≤ 2*((n:ℤ)*h) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by omega) p
    have t := mul_le_mul_of_nonneg_right (show (j.val:ℤ) ≤ 2 by omega) p
    exact (v _ (by positivity) (by rw [add_mul];omega)).1
  have u₀ := Chains.delayed l F (1+k*h) temp (fun _ => tr_cont _ c) z
  refine tilted_hankel u₀ ρ _ _ ?_
  intro x y
  unfold F window
  rw [tr_tr,Chains.site_shift _ _ _ c c]
  push_cast
  ring_nf

end Swap
end Mixed

#print axioms Mixed.Swap.Envelope.small
#print axioms Mixed.Swap.Envelope.base
#print axioms Mixed.Swap.Envelope.tilt

end YMCS.Torus.WilsonLoop.Time
