import CutGrid
import ThreePanels

/-!
# Direct purity tests that require no choice of trial vector
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical InnerProductSpace ComplexConjugate
namespace YMCS.Five.Exterior.Slab.Integrated
open Torus Torus.ShortTrace

open Matrix
open scoped ComplexOrder MatrixOrder
open Strip.Cutoff
variable {ι I : Type} [Fintype ι] [Fintype I]
  {p : ι → ℝ} {P F D : ι → Matrix I I ℂ}
  {A B C : Matrix I I ℂ} {c v ε : ℝ} {r : ℕ}

open Torus.ObservationGrid
variable {l : ℕ} {S R x y d : ℝ} {H : Period → ℝ}

variable [DecidableEq I]

lemma purity_split (h : Law p) (a : ∀ x, (F x).trace.re = 1) :
    1 - (avg p F * avg p F).trace.re = softness p F + fluct p F := by
  rw [← cost_split h,Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re,avg_mass h a]

theorem purity_estimate (h : Law p) (a : ∀ x, (F x).trace.re = 1)
    (b : ∀ x, (F x).PosSemidef) (e : Estimate p F v)
    (t : (avg p F * avg p F).trace.re ≤ d + ε) :
    1 - (softness p F + v + ε) ≤ d := by
  linarith only [e.bound h (fun x => (b x).1),purity_split h a,t]

def PureCut (d c : ℝ) :=
  ∃ (ι I : Type) (_ : Fintype ι) (_ : Fintype I) (_ : DecidableEq I)
    (p : ι → ℝ) (F : FieldM ι I) (v ε : ℝ),
    Law p ∧ (∀ x, (F x).trace.re = 1) ∧ (∀ x, (F x).PosSemidef) ∧
    Estimate p F v ∧ (avg p F * avg p F).trace.re ≤ d + ε ∧
    softness p F + v + ε ≤ c

theorem PureCut.lower (z : PureCut d c) : 1-c ≤ d := by
  obtain ⟨_,_,_,_,_,_,_,_,_,h,a,b,e,t,w⟩ := z
  exact (sub_le_sub_left w 1).trans (purity_estimate h a b e t)

/-- The three shapes can use unrelated approximating sequences. -/
def PureShape (l : ℕ) (S R x y c : ℝ) :=
  ∃ᶠ o in shapeFilter S R (x,y), PureCut (rawMoment 1 l o 2) c

theorem PureShape.lower (h : Candidate 1 l H) (j : 0 < S) (q : 0 < R)
    (u : 0 < x) (w : 0 < y) (z : PureShape l S R x y c) :
    1-c ≤ purity (box H R) x y := by
  have k := raw_moment_limit (u:=(x,y)) (m:=2) one_pos h q j u w (by decide)
  have a := ge_of_tendsto_of_frequently k (z.mono fun _ e => e.lower)
  simpa only [purity,probMoment,logPower,Nat.cast_ofNat] using a

#print axioms purity_split
#print axioms purity_estimate
#print axioms PureCut.lower
#print axioms PureShape.lower

end YMCS.Five.Exterior.Slab.Integrated
