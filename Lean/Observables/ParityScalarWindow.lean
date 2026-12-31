import ParityScalarLimit
/-!
# Uniform validity of every local scalar test on the physical window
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

open YMCS.Curvature.Block.Matching Cluster
variable {S : LadderScheme l τ 1} {r : Rule S.setup} {hL : 0 < L}
    {P : Controls} {v : ℕ+} {u w b : ℕ}
namespace Aligned
variable (A : Aligned S r hL g v P u w) (t : A.Path)
open Flow Retained Passage Scalar
open YMCS.Curvature.Block YMCS.Degrees
open Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
open YMCS.Curvature YMCS.Curvature.Scales
variable (γ D K : ℝ) (p n : ℕ)

lemma ready_of_price (j : Fin (A.h.n+1)) (hg : 0 < g) (hn : n ≤ j.val) {δ : ℝ}
    (m : majorant r (L*g/4) γ D K p n (A.h.x j) (running (L:=L) (separationIndex v l u) g) ≤ δ)
    (e : Release.threshold S.setup (3*(L*g/4)^3) * running (L:=L) (separationIndex v l u) g ≤
      (l.val:ℝ) * A.h.x j) :
    A.stepReady t j γ D K p n δ := by
  refine ⟨?_, (A.step_price t γ D K p n j hg hn).trans m⟩
  apply Release.loss_small _ _ (by positivity : 0 ≤ 3*(L*g/4)^3)
    (t.volume_edge j (A.physical_size t hg))
  apply le_of_mul_le_mul_right _ (t.edge j).w.hz
  rw [mul_comm (t.edge j).w.β]
  exact e.trans_eq (A.input_product t j).symm

theorem price_window (r : Rule S.setup) (hL : 0 < L) (hg : 0 < g) (v : ℕ+)
    (b : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r₀ : ℕ in atTop, ∀ᶠ u : ℕ in atTop, ∀ w : ℕ, b+n+r₀ ≤ w →
      ∀ {P : Controls} (A : Aligned S r hL g v P u w) (t : A.Path),
        A.priceWindow t γ D K p b n r₀ δ := by
  have a (k : Fin (2*(b+n))) :=
    small_step γ D K p r L g v (x:=position l k) (by unfold position; positivity) hδ
  filter_upwards [eventually_all.mpr a] with r₀ h
  filter_upwards [eventually_all.mpr h,eventually_ge_atTop (b+n)] with u data hu
  intro w hw P A t j hj
  simp only [middle,mem_filter,mem_univ,true_and] at hj
  refine ⟨by omega,?_⟩
  intro i lo hi
  change j.val-n ≤ i.val at lo
  change i.val < j.val at hi
  let k : Fin (2*(b+n)) := ⟨i.val-(w-(b+n)),by omega⟩
  have hw₀ : b+n ≤ w := by omega
  have a : A.index hu hw₀ k = i := by
    apply Fin.ext
    simp only [index,place,k]
    omega
  have x := A.relative hu hw₀ hg k
  rw [a] at x
  apply A.ready_of_price t γ D K p r₀ i hg (by omega)
  · rw [x]; exact (data k).1
  · rw [x]; exact (data k).2

#print axioms ready_of_price
#print axioms price_window
end Aligned
end YMCS.Torus.ParityClover.Grid
end
