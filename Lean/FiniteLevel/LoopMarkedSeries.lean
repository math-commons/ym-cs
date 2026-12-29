import LoopMarkedFreeze

/-!
# Continuous dependence of tag series on closed angle disks
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.SpatialCost
open YMCS.Occurrence YMCS.Evaluation
variable {J K I : Type}

open scoped YMCS.AbsoluteSeries
open YMCS.RowSubstitution
variable {U : Type}

lemma ev_cont (F : Series J) : ContinuousOn (fun z => ev z F) {z | disk z} := by
  refine continuousOn_tsum (f:=fun n z => Occurrence.power z n * entry n F) ?_
    (absolute F).1 ?_
  · intro n
    unfold Occurrence.power Finsupp.prod
    exact (show Continuous _ by fun_prop).continuousOn
  intro n z hz
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) ((character z hz).le n)

lemma map_cont (j : J ⊕ U) : Continuous (fun y : J → ℂ => freezeMap U y j) := by
  rcases j with i|i
  · exact atom_zero_continuous.comp (continuous_apply i)
  exact continuous_const

lemma frozen_cont (R : Series (J ⊕ U)) : ContinuousOn (fun z => frozen z R) {z | disk z} := by
  refine continuousOn_tsum (f:=fun n z => block R (freezeMap U z) n) ?_
    (absolute R).1 ?_
  · intro n
    exact (continuous_const.mul (continuous_finsetProd _ (fun i _ => map_cont i.1))).continuousOn
  intro n z hz
  rw [block]
  refine (norm_mul_le _ _).trans ?_
  rw [norm_atom]
  apply mul_le_of_le_one_right (norm_nonneg _)
  apply (Finset.norm_prod_le _ _).trans
  exact prod_le_one (fun _ _ => norm_nonneg _)
    (fun i _ => (boundNorm _ _).trans (freezeMap_cost z hz i.1))

def seriesAt (R : Series (J ⊕ U)) (y : J → ℂ) := NormedSpace.exp (frozen y R)

lemma series_cont (R : Series (J ⊕ U)) : ContinuousOn (seriesAt R) {z | disk z} :=
  NormedSpace.exp_continuous.comp_continuousOn (frozen_cont R)

lemma disk_compact [Fintype J] : IsCompact {z : J → ℂ | disk z} := by
  have e : {z : J → ℂ | disk z} = Metric.closedBall 0 1 := by
    ext z
    rw [Set.mem_setOf_eq,Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    rfl
  exact e.symm ▸ isCompact_closedBall _ _

lemma series_bounded [Fintype J] (R : Series (J ⊕ U)) :
    ∃ C, ∀ y, disk y → ‖seriesAt R y‖ ≤ C :=
  disk_compact.exists_bound_of_continuousOn (series_cont R)

lemma series_ev (R : Series (J ⊕ U)) {y : J → ℂ} (hy : disk y) {x : U → ℂ} (hx : disk x) :
    ev x (seriesAt R y) = Complex.exp (ev (Sum.elim y x) R) := by
  rw [← freeze_ev y hy R x hx]
  exact exponential (character x hx) _

#print axioms ev_cont
#print axioms frozen_cont
#print axioms series_cont
#print axioms series_bounded
#print axioms series_ev
end YMCS.Torus.WilsonLoop.Marked
