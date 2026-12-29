import TorusObservables
import ExactBlocking
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Classical
namespace YMCS.Torus.Current
variable {N : Shape} {O : Field N → ℂ} (β : ℝ) (k : ℤ)

/-- Source acts solely on the Wilson determinants. No log or inverse. -/
def source (O : Field N → ℂ) (V : Field N) : ℂ :=
  ∫ U, (gauge β U : ℂ) * O U * determinant k (V * U) ∂prior N

theorem move (h : Continuous O) (V : Field N) :
    source β k O V =
      ∫ U, (gauge β (V⁻¹ * U) : ℂ) * O (V⁻¹ * U) * determinant k U ∂prior N := by
  let F := fun U : Field N =>
    (gauge β (V⁻¹ * U) : ℂ) * O (V⁻¹ * U) * determinant k U
  have a : Continuous (fun U : Field N => V⁻¹ * U) := continuous_const.mul continuous_id
  have m : Continuous F :=
    ((Complex.continuous_ofReal.comp ((gauge_continuous β).comp a)).mul
      (h.comp a)).mul (determinant_continuous k)
  have p : MeasurePreserving (fun U => V * U) (prior N) (prior N) := by
    unfold prior
    exact measurePreserving_mul_left _ V
  have q := integral_map p.measurable.aemeasurable
    (m.measurable.aestronglyMeasurable (μ := Measure.map (fun U => V * U) (prior N)))
  rw [p.map_eq] at q
  simpa only [source,F,inv_mul_cancel_left] using q.symm

theorem transverse (x : Site N) (i : Axis) (V U : Field N)
    (v : ∀ y j, j ≠ i → V (y,j) = 1) : clover (V * U) x i = clover U x i := by
  have p : i+1 ≠ i := by fin_cases i <;> decide
  have q : i+2 ≠ i := by fin_cases i <;> decide
  simp only [clover,leaf,path,face,Pi.mul_apply,v _ _ p,v _ _ q,one_mul]

theorem conjugate (h : Continuous O) (o : ∀ g U, O (rotate g U) = O U)
    (g : Frames N) (V W : Field N)
    (w : ∀ e, W e = g e.1 * V e * (g e.1)⁻¹) :
    source β k O W = source β k O V := by
  let F := fun U : Field N => (gauge β U : ℂ) * O U * determinant k (W * U)
  have m : Continuous F :=
    ((Complex.continuous_ofReal.comp (gauge_continuous β)).mul h).mul
      ((determinant_continuous k).comp (continuous_const.mul continuous_id))
  have s (U : Field N) : W * rotate g U = rotate g (V * U) := by
    funext e
    simp only [Pi.mul_apply,w,rotate]
    group
  change (∫ U, F U ∂prior N) = _
  rw [Vacuum.Slice.change_variables g m.measurable]
  simp only [F,s,determinant_rotated,o,gauge,energy_rotated,source]

/-- A source away from x may be kept on. At x change one outgoing link.
A color flip at x pairs h and its inverse, before taking any derivative. -/
theorem even_at (c : Continuous O) (o : ∀ g U, O (rotate g U) = O U)
    (x : Site N) (j : Axis) (V : Field N) (v : ∀ i, V (x,i) = 1)
    (h r : SU) (flip : r * h * r⁻¹ = h⁻¹) :
    source β k O (Function.update V (x,j) h⁻¹) =
    source β k O (Function.update V (x,j) h) := by
  let g : Frames N := fun y => if y = x then r else 1
  apply conjugate β k c o g
  rintro ⟨y,i⟩
  by_cases t : y = x
  · subst y
    by_cases s : i = j
    · subst i
      simp [g,flip]
    · simp [g,Function.update_of_ne (show (x,i) ≠ (x,j) by simp [s]),v]
  · simp [g,t]

/-- Exact diagonal clover test for arbitrary finite shifts and all signed levels. -/
theorem diagonal (c : Continuous O) (x : Site N) (i : Axis) (a b : Color)
    (V : Field N) (v : ∀ y j, j ≠ i → V (y,j) = 1)
    (o : ∀ U, O (V⁻¹ * U) = O U) :
    source β k (fun U => O U * clover U x i a b) V =
      ∫ U, (gauge β (V⁻¹ * U) : ℂ) * (O U * clover U x i a b) *
        determinant k U ∂prior N := by
  have h : Continuous (fun U : Field N => clover U x i a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp (clover_continuous x i))
  have u : ∀ y j, j ≠ i → V⁻¹ (y,j) = 1 := by
    intro y j t
    simp only [Pi.inv_apply,v _ _ t,inv_one]
  rw [move β k (O := fun U => O U * clover U x i a b) (c.mul h)]
  simp only [o,transverse _ _ _ _ u]

end YMCS.Torus.Current
end
