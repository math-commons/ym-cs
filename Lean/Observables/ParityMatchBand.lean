import ParityLagLocal
import ParityLagSign
import ParityLagSelection
/-!
# A perturbative matching target with no higher density term

The continuum approximation below has no matching hypothesis. Comparing
its finite sum to the centered Gaussian model is a separate inequality.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ}

open Cluster Carry.Linked
variable {S : LadderScheme l τ 1} {r : Rule S.setup} {hL : 0 < L}
    {P : Controls} {v : ℕ+} {u w b : ℕ}

namespace Aligned
variable (A : Aligned S r hL g v P u w) (hu : b ≤ u) (hw : b ≤ w) (far : b+b ≤ w)
  (t : A.Path) (q : t.Readings) (c : t.Expansions) (V : t.Views b)

def matchedCoeff (i : Fin (2*b)) :=
  let j := A.index hu hw i
  (t.sampledMain q j + t.recentTransport j (A.within hu hw far i).1 c V) /
    distance L (fraction (separationIndex v l u))

theorem reduce (e : t.SharedReadings q) :
    A.lagCoeff hu hw t q c V = A.matchedCoeff hu hw far t q c V := by
  funext i
  unfold lagCoeff matchedCoeff
  exact congrArg (· / distance L (fraction (separationIndex v l u)))
    (e.limited _ (A.within hu hw far i).1 c V)
end Aligned

def bandValues (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L) (g : ℝ)
    (v : ℕ+) (P : Controls) (b u w : ℕ) : Set ℝ :=
  {x | ∃ (hu : b ≤ u) (hw : b ≤ w) (far : b+b ≤ w)
    (A : Aligned S r hL g v P u w) (t : A.Path) (q : t.Readings)
    (c : t.Expansions) (V : t.Views b), t.SharedReadings q ∧
      x = ∑ i, A.matchedCoeff hu hw far t q c V i}

theorem lagAccurate.bands {hg : 0 < g} {ε : ℝ}
    (e : lagAccurate S r hL hg v P ε b) :
    ∀ᶠ u in atTop, ∀ᶠ w in atTop,
      (bandValues S r hL g v P b u w).Nonempty ∧
      ∀ x ∈ bandValues S r hL g v P b u w,
        |continuumOdd hL (separationIndex v l u) hg - x| < ε := by
  filter_upwards [e] with u hv
  filter_upwards [hv] with w ha
  obtain ⟨hu,hw,far,⟨A⟩,all⟩ := ha
  obtain ⟨⟨t⟩,d⟩ := all A
  obtain ⟨_,⟨c⟩,⟨V⟩,_⟩ := d t
  obtain ⟨q,eq⟩ := t.shared_readings
  refine ⟨⟨_,hu,hw,far,A,t,q,c,V,eq,rfl⟩,?_⟩
  rintro x ⟨_,_,_,A',t',q',c',V',a,rfl⟩
  rw [← A'.reduce hu hw far t' q' c' V' a]
  exact ((all A').2 t').2.2.2 q' c' V'

theorem quadratic_history (ht : 0 < τ) (hg : 0 < g) :
    ∃ (l : ℕ+) (S : LadderScheme l τ 1) (r : Rule S.setup), 32 ≤ l.val ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ b in atTop,
      ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ hL : 0 < L, ∀ᶠ v : ℕ+ in atTop, ∃ P : Controls,
        fullFamily S r hL g v P ∧
        ∀ᶠ u in atTop, ∀ᶠ w in atTop,
          (bandValues S r hL g v P b u w).Nonempty ∧
          ∀ x ∈ bandValues S r hL g v P b u w,
            |continuumOdd hL (separationIndex v l u) hg - x| < ε := by
  obtain ⟨l,S,r,hl,f⟩ := finite_history ht hg
  refine ⟨l,S,r,hl,fun ε he => ?_⟩
  filter_upwards [f ε he] with b h
  filter_upwards [h] with L good hL
  filter_upwards [good hL] with v y
  obtain ⟨P,a,e⟩ := y
  exact ⟨P,a,e.bands⟩

theorem band_comparison {x : ℝ} (hx : x ∈ bandValues S r hL g v P b u w)
    (h : x ≤ model (separationIndex v l u) g (meshIndex l w) + reserve g) :
    lagComparison S r hL g v P b u w := by
  obtain ⟨hu,hw,far,A,t,q,c,V,e,rfl⟩ := hx
  exact ⟨hu,hw,far,A,t,q,c,V,by rw [A.reduce hu hw far t q c V e]; exact h⟩

#print axioms Aligned.reduce
#print axioms lagAccurate.bands
#print axioms quadratic_history
#print axioms band_comparison
end YMCS.Torus.ParityClover.Grid
end
