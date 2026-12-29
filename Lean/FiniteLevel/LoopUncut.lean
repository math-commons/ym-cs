import LoopLimit
/-!
# Removing the spatial cutoff completely by taking its radius to two
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop
open LatticePaths Vacuum
variable {N : Shape}

open Bridge
open YMCS.Marked.FiniteLevel.FiveBox
open SiteCut Wall
variable {d : ℕ} (e : (N 2).val = Wall.twice d + 1) (l : ℕ) (β : ℝ)

lemma full (U : Field N) : admitted 2 U = 1 := by
  apply prod_eq_one
  intro a _
  let D := plaquette a.1 (a.2+1) (a.2+2)
  have h : ‖D.value U - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by
    rw [norm_one]; linarith only [D.bound U])
  rw [D.norm_error,D.half] at h
  have z : mark true a U ≤ 2 := by
    dsimp only [D] at h
    rw [plaquette_hol] at h
    exact h
  change 1 - ramp 2 (mark true a U) = 1
  rw [ramp,max_eq_left ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr z) (by norm_num))),sub_zero]

lemma full_Z (N : Shape) (β : ℝ) (l : ℕ) : capped N β l (ramp 2) = Z N β l := by
  change (∫ U, density β l U * (admitted 2 U : ℂ) ∂prior N) = _
  simp only [full,Complex.ofReal_one,mul_one]
  rfl

def total := ∫ X, (fixed e l β 2 X).re ∂Plane.sides N

lemma total_real : Z N β l = (total e l β : ℂ) := by rw [← full_Z,mass e]; rfl

include e in
theorem total_pos (a : EvenBox N) (b : 1 ≤ β) : 0 < total e l β := by
  obtain ⟨D,p⟩ := Forest.prices (by norm_num : (0:ℝ) < 1)
  have z := Near.partition_pos a p (zero_le_one.trans b) (radius N b (l:ℤ))
  have h : 0 ≤ total e l β := integral_nonneg fun x => (fixed_real e l β 2 x).2
  rwa [total_real e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h] at z

lemma unrestricted {f : Plane.Links N → ℂ} (cf : Continuous f) :
    expectation β l (fun U => f (Plane.links e U 0)) =
      (∫ X, f X * fixed e l β 2 X ∂Plane.sides N) / ↑(total e l β) := by
  rw [← disintegrate e l β 2 cf,expectation,total_real e,probe]
  simp only [full,Complex.ofReal_one,mul_one]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

lemma even_time (a : EvenBox N) : ∃ d, (N 2).val = Wall.twice d + 1 := by
  obtain ⟨i,h⟩ := a 2
  refine ⟨i+1,?_⟩
  rw [h]
  unfold endIndex Wall.twice
  omega

#print axioms full
#print axioms full_Z
#print axioms total_real
#print axioms total_pos
#print axioms unrestricted
#print axioms even_time

end YMCS.Torus.WilsonLoop
