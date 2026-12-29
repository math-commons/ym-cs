import LoopMarkedBudget
import LiftSplit

/-!
# Evaluating the whole distributed perturbation on the clipped high box
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

open Cells Slice YMCS.Ward.Path
open YMCS.AbsoluteSeries YMCS.SpatialCost
open Slice.BoundMarks (Live Letter)
variable {n : ℕ} {l : ℕ+} {M : Shape} {J : Type} {m H : ℝ}
    (s : Scale l m H) (P : Parameters)
    (p : J → Point (fine l M) 1)
    (A : Fin n → AbsoluteSeries.A (TwoFields.Key l M J))
    (q : Fin n → Site (fine l M)) (σ : ℝ)

theorem one_target (T : AbsoluteSeries.A (TwoFields.Key l M J)) (o : Site (fine l M))
    (x : J → ℂ) (X : Modes l M) (h : X ∈ Gibbs.box (Free l M) (P.δ/P.t)) :
    source (letter s p (fun _ : Fin 1 => T) (fun _ => o) σ) P
        ((costed s p (fun _ : Fin 1 => T) (fun _ => o) σ).eval x) X =
      BoundMarks.value s P.t X x T := by
  let i : Live l M J → Letter l M J 1 := fun a => (0,a)
  have hi : Function.Injective i := fun _ _ h => congrArg Prod.snd h
  unfold source
  rw [← hi.tsum_eq]
  · apply tsum_congr
    intro a
    rw [letter_term,BoundMarks.term _ _ _ _ _ X h]
    rfl
  · rintro ⟨j,a⟩ _
    exact ⟨a,Prod.ext (Subsingleton.elim _ _) rfl⟩

def all_values (ε : ℝ) (x : J → ℂ) (X : Modes l M) :=
  ∑ i, BoundMarks.value s ε X x (A i)

theorem read_all [LinearOrder (Free l M)] (hσ : 0 ≤ σ)
    (d : Distributed (letter s p A q σ) P)
    (x : J → ℂ) (hx : ∀ j, ‖x j‖ ≤ 1)
    (X : Modes l M) (h : X ∈ Gibbs.box (Free l M) (P.δ/P.t)) :
    source (letter s p A q σ) P ((costed s p A q σ).eval x) X =
      all_values s A P.t x X := by
  have k := source_sum (letter s p A q σ) P _ (d.row _ _)
    ((costed s p A q σ).bound hσ x hx) X
  unfold source all_values
  rw [k.tsum_prod,tsum_fintype]
  apply sum_congr rfl
  intro i _
  apply tsum_congr
  intro a
  rw [letter_term,BoundMarks.term _ _ _ _ _ X h]
  rfl

lemma read_scale (T : AbsoluteSeries.A (TwoFields.Key l M J)) (c : ℝ)
    (ε : ℝ) (x : J → ℂ) (X : Modes l M) :
    BoundMarks.value s ε X x (c • T) = (c : ℂ)*BoundMarks.value s ε X x T := by
  rw [BoundMarks.value,BoundMarks.value,← tsum_mul_left]
  apply tsum_congr
  intro a
  rw [AbsoluteSeries.scale,Complex.real_smul,mul_left_comm]

#print axioms one_target
#print axioms read_all
#print axioms read_scale
end YMCS.Torus.WilsonLoop.Marked
