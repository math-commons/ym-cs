import JetStationaryLeading
import ParitySplitSign
/-!
# Connected and individual fields of a clover history at arbitrary retained configurations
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
variable {l : ℕ+} {τ : ℝ} {g L : ℝ} {N M : Shape}

open Cluster Carry.Linked
variable (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L)
    {P : Cluster.Controls} {v m : ℕ+} {j u w b : ℕ} {a : ℝ}

variable {S r hL}
namespace Aligned
variable (A : Aligned S r hL g v P u w) (t : A.Path)

lemma empty : t.Empty := t.start.1

variable {m₀ : ℕ}
def microscopic (y : t.Trail m₀) (i : Fin 2) :=
  let m := separationIndex v l u
  let j := meshIndex l w
  let f := t.frame 0
  Bare.field (grid m j hL).a f.scale 1 (grid m j hL).ref (distance L (fraction m))
    (labels diagonal shear i) (address f.grid (sites L (fraction m)).2 i) (f.atPoint (y.pt 0))

lemma initial (y : t.Trail m₀) (i : Fin 2) : y.mark i 0 = A.microscopic t y i := by
  rw [Linked.Trail.mark,Frame.mark,t.start.2 i]
  rfl

theorem relay (hm : m₀ ≤ A.h.n+1) (x : (t.frame m₀).Point) :
    ∃ y : t.Trail m₀, y.pt m₀ = x ∧
      (∀ i, (t.refAt m₀ hm).value x i = ((A.microscopic t y i).re:ℂ)) ∧
      (∀ q : t.Readings, ‖(t.frame m₀).bond x -
        ∑ i ∈ prefixSet (A.h.n+1) m₀, y.leading q i‖ ≤
          2*r.oddBond (running (L:=L) (separationIndex v l u) g) (t.frame m₀).scale +
            tangentCost r) ∧
      ∀ c : t.Expansions,
        (∀ n : ℕ, n ≤ 2 → ‖(t.frame m₀).bond x -
          ∑ i ∈ prefixSet (A.h.n+1) m₀, y.term c n i‖ ≤
          2*(r.integrated n * running (L:=L) (separationIndex v l u) g ^ n)) ∧
        ∀ i, ‖(t.frame m₀).mark x i - A.microscopic t y i -
          ∑ j ∈ prefixSet (A.h.n+1) m₀, y.drift c i j‖ ≤
            r.markPrice * running (L:=L) (separationIndex v l u) g ^ 3 * (2*(1/(t.frame m₀).scale)) := by
  obtain ⟨y,rfl⟩ := t.trails m₀ hm x
  refine ⟨y,rfl,?_,fun q => y.leading_error q hm (A.empty t),fun c =>
    ⟨fun n hn => y.generated hm c n hn (A.empty t),?_⟩⟩
  · intro i
    rw [← A.initial t y i]
    exact y.deterministic hm i
  intro i
  rw [← A.initial t y i]
  exact y.individual hm c i

#print axioms initial
#print axioms relay
end Aligned
end YMCS.Torus.ParityClover.Grid
end
