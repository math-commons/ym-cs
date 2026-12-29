import LevelCubeCap
import ContourCompact
/-!
# Splitting one coordinate in a finite product measure
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Bend
open YMCS.Contour
variable {ι E F : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {μ : Measure E}
    {f g : (ι → E) → ℂ} {i : ι} {K : Set E}
omit [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem one_coordinate [SigmaFinite μ] (i : ι)
    (hf : Integrable f (Measure.pi fun _ => μ))
    (hg : Integrable g (Measure.pi fun _ => μ))
    (eq : ∀ x, ∫ y, f (Function.update x i y) ∂μ = ∫ y, g (Function.update x i y) ∂μ) :
    ∫ x, f x ∂Measure.pi (fun _ => μ) = ∫ x, g x ∂Measure.pi (fun _ => μ) := by
  let p (j : ι) := j = i
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => E) p
  have m := (measurePreserving_piEquivPiSubtypeProd
    (α:=fun _ : ι => E) (fun _ => μ) p).symm e
  letI : Unique (Subtype p) := ⟨⟨⟨i,rfl⟩⟩,fun j => Subtype.ext j.property⟩
  letI : Fintype (Subtype p) := Subtype.fintype p
  let u := MeasurableEquiv.piUnique (fun _ : Subtype p => E)
  have h := measurePreserving_piUnique (X:=fun _ : Subtype p => E) (fun _ => μ)
  rw [← m.integral_comp' f,← m.integral_comp' g,
    integral_prod_symm (fun z => f (e.symm z)) (m.integrable_comp_of_integrable hf),
    integral_prod_symm (fun z => g (e.symm z)) (m.integrable_comp_of_integrable hg)]
  apply integral_congr_ae
  refine ae_of_all _ fun w => ?_
  let x := e.symm (0,w)
  have a (v : Subtype p → E) : e.symm (v,w) = Function.update x i (u v) := by
    funext j
    by_cases h₀ : j = i
    · subst j
      rw [Function.update_self]
      change (Equiv.piEquivPiSubtypeProd p (fun _ => E)).symm (v,w) i = _
      rw [Equiv.piEquivPiSubtypeProd_symm_apply,dif_pos (show p i from rfl)]
      rfl
    rw [Function.update_of_ne h₀]
    change (Equiv.piEquivPiSubtypeProd p (fun _ => E)).symm (v,w) j =
      (Equiv.piEquivPiSubtypeProd p (fun _ => E)).symm (0,w) j
    rw [Equiv.piEquivPiSubtypeProd_symm_apply,Equiv.piEquivPiSubtypeProd_symm_apply,
      dif_neg (show ¬p j from h₀),dif_neg (show ¬p j from h₀)]
  simp only [a]
  exact (h.integral_comp' (fun y => f (Function.update x i y))).trans
    ((eq x).trans (h.integral_comp' (fun y => g (Function.update x i y))).symm)

#print axioms one_coordinate

end Bend

end YMCS.Level.PureGuard
