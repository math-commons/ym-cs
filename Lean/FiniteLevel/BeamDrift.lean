import BeamFour
import BeamInterior
/-!
# Detecting the limiting gap by one drifting four-date window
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

variable {n d m : ℕ → ℕ} {a : ℕ → ℝ} {C : ∀ i, Channel (n i)}
variable {r K : ℝ} {μ : FiniteMeasure Band}

lemma drift {P : ℕ → ℕ → Prop} (h : ∀ j, ∀ᶠ i in atTop, P i j) :
    ∃ w : ℕ → ℕ, Tendsto w atTop atTop ∧ ∀ᶠ i in atTop, P i (w i) := by
  refine ⟨fun i => Nat.findGreatest (P i) i, tendsto_atTop.2 (fun j => ?_), ?_⟩
  · filter_upwards [eventually_ge_atTop j,h j] with i u v
    exact Nat.le_findGreatest u v
  filter_upwards [h 0] with i v
  exact Nat.findGreatest_spec (Nat.zero_le i) v

def Enough (n d : ℕ → ℕ) := ∀ j : ℕ, ∀ᶠ i in atTop, j*d i ≤ n i

theorem OnGrid.recover (g : OnGrid C d μ) (e : Enough n d) (p : 0 < (μ:Measure Band) active)
    (h : Cut μ r) {s : ℝ} (q : r < s) : ∃ m, Four C d m s := by
  let P := fun i j => (j+1+3)*d i ≤ n i ∧
    bend (C i).curve (d i) (j+1+1) ≤ s * bend (C i).curve (d i) (j+1)
  have a (j : ℕ) : ∀ᶠ i in atTop, P i j := by
    have u : curv μ (j+1) < s * curv μ j :=
      (h.ratio j).trans_lt (mul_lt_mul_of_pos_right q (curv_pos p j))
    obtain ⟨z,lo,hi⟩ := exists_between u
    have v := (g.limit (j+1)).eventually (ge_mem_nhds lo)
    have k := ((g.limit j).const_mul s).eventually (le_mem_nhds hi)
    filter_upwards [e (j+1+3),v,k] with i b l r
    exact ⟨b,le_trans l r⟩
  obtain ⟨w,u,y⟩ := drift a
  exact ⟨fun i => w i+1,tendsto_atTop_mono (fun i => Nat.le_succ (w i)) u,
    y.mono (fun _ k => k.1),y.mono (fun _ k => k.2)⟩

theorem OnGrid.early_iff (g : OnGrid C d μ) :
    0 < (μ:Measure Band) active ↔ ∃ ε : ℝ, 0 < ε ∧ Early C d ε := by
  have b := (g 1 (by decide)).sub (g 2 (by decide))
  norm_num only [Nat.cast_ofNat,Nat.cast_one,one_mul] at b
  rw [← activity μ (s:=1) (t:=2) zero_lt_one (by norm_num),← sub_pos]
  constructor
  · intro l
    obtain ⟨ε,v,h⟩ := exists_between l
    exact ⟨ε,v,b.eventually (le_mem_nhds h)⟩
  rintro ⟨ε,v,h⟩
  exact v.trans_le (ge_of_tendsto b h)

#print axioms OnGrid.recover
#print axioms OnGrid.early_iff

end Beam
end YMCS.Torus.WilsonLoop.Time
