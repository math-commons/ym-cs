import LevelWeakPaid
/-!
# Nonvanishing for all finite quadratic families in three-dimensional mode balls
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
variable [Fintype ι] [Fintype α] [NormedSpace ℝ E] [BorelSpace E]
    [FiniteDimensional ℝ E]

theorem integral (ν : Measure E) [ν.IsAddHaarMeasure] (hr : 0 < r)
    (hd : Module.finrank ℝ E = 3) (small : ∀ i, row T i ≤ 1/1048576) :
    ∃ D : (ι → E) → ℂ, (∀ X, (∀ i, ‖X i‖ ≤ r) → D X = ∑ a, T.f a X) ∧
      (∫ x, Complex.exp (D x) ∂Conditioned.product ν r) ≠ 0 := by
  letI : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  refine ⟨(data T hr).sum univ,recover T hr,?_⟩
  cases isEmpty_or_nonempty ι with
  | inl h =>
    letI : IsProbabilityMeasure (Conditioned.law ν r) := Conditioned.prob ν hr
    letI : IsProbabilityMeasure (Conditioned.product (ι:=ι) ν r) := by
      unfold Conditioned.product
      infer_instance
    let D := (data T hr).sum univ
    have eq : (fun x => Complex.exp (D x)) = fun _ : ι → E => Complex.exp (D 0) :=
      funext fun x => congrArg _ (congrArg D (Subsingleton.elim x 0))
    change (∫ x, Complex.exp (D x) ∂Conditioned.product ν r) ≠ 0
    rw [eq,integral_const,probReal_univ,one_smul]
    exact Complex.exp_ne_zero _
  | inr h =>
    obtain ⟨i⟩ := h
    have H := (YMCS.Contour.physical ν (data T hr) hr hd (fun x hx => Q_eq x hx)
      (paid T hr small) (by change 1 * (1/1048576:ℝ) ≤ _; norm_num) (mem_univ i)).1
    rw [Complex.exp_eq_exp_ℂ]
    exact H.ne_zero

#print axioms integral

end Weak

end YMCS.Level.PureGuard
