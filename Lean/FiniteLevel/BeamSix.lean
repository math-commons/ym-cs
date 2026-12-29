import BeamPair
import LoopTimeAuxCCPair
/-!
# Two early and four late readings of the same normalized observable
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

namespace Beam
open Track
open Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
open Plane Charge.Aux YMCS.TimeCycle
variable {I J : Type} [Fintype I] [Fintype J]

variable {n d m : ℕ → ℕ} {a : ℕ → ℝ} {B : ∀ i, Cube (n i)}
variable {r s : ℝ} {ν : Label → FiniteMeasure Band} {φ : ℕ → ℕ}

def PairTest (B : ∀ i, Cube (n i)) (d : ℕ → ℕ) : Prop :=
  First B d ∧ ∃ (r : ℝ) (m : ℕ → ℕ), 0 < r ∧ r < 1 ∧ Window B d m r

def Signal (ν : Label → FiniteMeasure Band) : Prop :=
  Lit ν ∧ ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ y, Cut (ν y) r

theorem Joint.pairGrid (z : Joint B a φ ν) (p : ∀ i, 0 < a i)
    (u : Tendsto (fun i => a i*d i) atTop (𝓝 1))
    (w : Tendsto (fun i => a i*n i) atTop atTop) :
    PairGrid (n:=n ∘ φ) (fun i => B (φ i)) (d ∘ φ) ν := by
  intro y j b
  have v := u.mul_const (j:ℝ)
  rw [one_mul] at v
  refine z.at_date (y,false) j (by positivity) (fun i => slot _ (j*d (φ i))) ?_
  refine (v.comp z.increasing.tendsto_atTop).congr' ?_
  filter_upwards [z.increasing.tendsto_atTop.eventually (enough p u w j)] with i l
  simp only [Function.comp_apply,slot,Fin.val_mk,min_eq_right l,Nat.cast_mul]
  ring

theorem Joint.six (z : Joint B a φ ν) (p : ∀ i, 0 < a i) (b : Tendsto a atTop (𝓝 0))
    (u : Tendsto (fun i => a i*d i) atTop (𝓝 1))
    (w : Tendsto (fun i => a i*n i) atTop atTop) :
    Signal ν ↔ PairTest (n:=n ∘ φ) (fun i => B (φ i)) (d ∘ φ) := by
  have g := z.pairGrid p u w
  constructor
  · rintro ⟨l,r,c,v,h⟩
    have e : Enough (n ∘ φ) (d ∘ φ) :=
      fun j => z.increasing.tendsto_atTop.eventually (enough p u w j)
    obtain ⟨s,a1,a2⟩ := exists_between v
    obtain ⟨m,k⟩ := g.recover e l (fun y => h (y,false)) a1
    exact ⟨g.first.mp l,s,m,c.trans a1,a2,k⟩
  rintro ⟨l,r,m,c,v,h⟩
  refine ⟨g.first.mpr l,r,c,v,?_⟩
  rintro ⟨y,t⟩
  cases t
  · exact h.cut g c v y
  rw [← joint_pair B z p b w y]
  exact h.cut g c v y

#print axioms Joint.pairGrid
#print axioms Joint.six

end Beam
end YMCS.Torus.WilsonLoop.Time
