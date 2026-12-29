import LevelWeakTerms
/-!
# Disjoint assignment to one maximal real mode after coordinatewise cutoff
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Weak
open YMCS.Contour YMCS.Assignment YMCS.Monomials
variable {ι α E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
    {r : ℝ}
variable (T : Terms ι α E r)
abbrev Owners := Σ a, ↥(T.S a)

def pull (a : α) (X : ι → E) := T.f a (fun i => cut r (X i))

variable [LinearOrder ι]

def piece (w : Owners T) := part (T.S w.1) (Q r) w.2.val (pull T w.1)

lemma piece_bound (hr : 0 < r) (w : Owners T) (X : ι → E) :
    ‖piece T w X‖ ≤ T.B w.1 * Q r (X w.2.val)^2 := by
  unfold piece part
  split
  · next win =>
    exact T.quad _ _ (fun i => cut_size hr _) _ (le_max_left _ _)
      (fun i hi => (le_max_right _ _).trans (largest win hi))
  rw [norm_zero]
  exact mul_nonneg (T.nn _) (sq_nonneg _)

lemma piece_meas [BorelSpace E] [Fintype ι] (w : Owners T) : Measurable (piece T w) :=
  part_measurable _ (Q_meas _) _ ((T.meas _).comp
    (measurable_pi_lambda _ (fun i => (cut_meas _).comp (measurable_pi_apply i))))

lemma piece_dep (w : Owners T) (X Y : ι → E) (e : ∀ i ∈ T.S w.1, X i = Y i) :
    piece T w X = piece T w Y :=
  depends (Subset.refl _) _ _ (f := pull T w.1)
    (fun _ _ a => T.dep _ _ _ fun i hi => congrArg (cut r) (a i hi)) X Y e

#print axioms piece_bound
#print axioms piece_dep

end Weak

end YMCS.Level.PureGuard
