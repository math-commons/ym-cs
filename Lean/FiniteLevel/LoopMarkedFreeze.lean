import LoopMarkedMove

/-!
# Evaluating the angle variables while retaining the complete absolute series of tags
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

def freezeMap (U : Type) (y : J → ℂ) : J ⊕ U → Series U :=
  Sum.elim (fun i => atom 0 (y i)) (fun u => MeanSeries.letter u 1)

def frozen (y : J → ℂ) (R : Series (J ⊕ U)) : Series U :=
  subst R (freezeMap U y)

lemma freezeMap_cost (y : J → ℂ) (hy : disk y) (j : J ⊕ U) :
    cost (w (fun _ => ()) (le_refl (0:ℝ)) {()}) (freezeMap U y j) ≤ 1 := by
  rcases j with i|i
  · simpa [freezeMap,atomCost,w] using hy i
  simp [freezeMap,MeanSeries.letter,atomCost,w]

lemma freeze_bound (y : J → ℂ) (hy : disk y) (R : Series (J ⊕ U)) :
    ‖frozen y R‖ ≤ ‖R‖ := by
  have h := (AbsoluteComposition.controls (fun _ => ()) (le_refl (0:ℝ)) Set.univ
    (fun _ => ()) R (freezeMap U y) (fun _ => Set.mem_univ _) (freezeMap_cost y hy)).2
  exact (boundNorm _ _).trans (by simpa [frozen] using h)

lemma freeze_ev (y : J → ℂ) (hy : disk y) (R : Series (J ⊕ U))
    (v : U → ℂ) (hv : disk v) : ev v (frozen y R) = ev (Sum.elim y v) R := by
  have h : disk (Sum.elim y v) := by rintro (i|i); exact hy i; exact hv i
  apply AbsoluteComposition.eval (fun _ => ()) (le_refl (0:ℝ)) Set.univ (fun _ => ())
    R (freezeMap U y) (fun _ => Set.mem_univ _) (freezeMap_cost y hy)
    (character v hv) (character _ h)
  rintro (i|i)
  · change test _ (atom _ _) = _
    rw [basis_eval,(character v hv).zero,one_mul,Occurrence.point]
    rfl
  change test _ (atom _ _) = _
  rw [basis_eval,Occurrence.point,Occurrence.point,mul_one]
  rfl

lemma atom_zero_continuous : Continuous (atom (0 : U →₀ ℕ)) := by
  have d : Isometry (atom (0 : U →₀ ℕ)) := by
    apply Isometry.of_dist_eq
    intro x y
    have z : atom (0 : U →₀ ℕ) (x-y) = atom 0 x - atom 0 y := by
      apply Degrees.same
      intro m
      change _ = projection m _
      rw [map_sub]
      change _ = entry _ _ - entry _ _
      simp [readAtom]
      split <;> simp
    rw [dist_eq_norm,dist_eq_norm,← z,norm_atom]
  exact d.continuous

#print axioms freezeMap_cost
#print axioms freeze_bound
#print axioms freeze_ev
#print axioms atom_zero_continuous
end YMCS.Torus.WilsonLoop.Marked
