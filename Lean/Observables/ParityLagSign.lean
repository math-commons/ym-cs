import ParityLagLimit
/-!
# A strict margin from the finite list of retained Gaussian terms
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


def lagComparison (g : ℝ) (v : ℕ+) (P : Controls) (b u w : ℕ) :=
  ∃ (hu : b ≤ u) (hw : b ≤ w) (_ : b+b ≤ w)
    (A : Aligned S r hL g v P u w) (t : A.Path) (q : t.Readings) (c : t.Expansions) (V : t.Views b),
    (∑ i, A.lagCoeff hu hw t q c V i) ≤ model (separationIndex v l u) g (meshIndex l w) + reserve g

variable {S r hL}

theorem lagAccurate.margin {hg : 0 < g}
    (e : lagAccurate S r hL hg v P (reserve g/2) b) :
    ∀ᶠ u in atTop, (∃ᶠ w in atTop, lagComparison S r hL g v P b u w) →
      continuumOdd hL (separationIndex v l u) hg < -(reserve g/2) ∧
        Signal hg (geom (separationIndex v l u) hL) := by
  filter_upwards [e] with u good pass
  obtain ⟨w,⟨hu,hw,_,A,t,q,c,V,a⟩,_,_,_,_,h⟩ := (pass.and_eventually good).exists
  have p := (abs_lt.mp (((h A).2 t).2.2.2 q c V)).2
  have d : continuumOdd hL (separationIndex v l u) hg < -(reserve g/2) := by
    linarith only [p,a,model_bound (separationIndex v l u) hg (meshIndex l w)]
  exact ⟨d,signal_of_negative hg _ (neg_of_mul_neg_right
    (d.trans (neg_neg_of_pos (half_pos (reserve_pos hg)))) (pow_pos (geom _ hL).distance_pos 5).le)⟩

theorem fixed_history_test (ht : 0 < τ) (hg : 0 < g) :
    ∃ (l : ℕ+) (S : LadderScheme l τ 1) (r : Rule S.setup), 32 ≤ l.val ∧
      ∀ᶠ b in atTop, ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ hL : 0 < L, ∀ᶠ v : ℕ+ in atTop, ∃ P : Controls,
        fullFamily S r hL g v P ∧ lagAccurate S r hL hg v P (reserve g/2) b ∧
        ∀ᶠ u in atTop, (∃ᶠ w in atTop, lagComparison S r hL g v P b u w) →
          continuumOdd hL (separationIndex v l u) hg < -(reserve g/2) ∧
            Signal hg (geom (separationIndex v l u) hL) := by
  obtain ⟨l,S,r,hl,f⟩ := finite_history ht hg
  refine ⟨l,S,r,hl,?_⟩
  filter_upwards [f _ (half_pos (reserve_pos hg))] with b h
  filter_upwards [h] with L good hL
  filter_upwards [good hL] with v y
  obtain ⟨P,a,e⟩ := y
  exact ⟨P,a,e,e.margin⟩

#print axioms lagAccurate.margin
#print axioms fixed_history_test
end YMCS.Torus.ParityClover.Grid
end
