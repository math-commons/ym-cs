import ScaleJacobian
/-!
# Differentiating the scaled density gives a periodic divergence
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Real Finset Filter
open scoped Topology
namespace YMCS.Terminal.Band.Scale
variable {t : ℝ}

def flux (t : ℝ) (i : Fin 3) (q : Triple) :=
  t^2 * even q * sin (q i) * cos (q (i+1)) * cos (q (i+2)) / M t q ^ 2

def localRate (t : ℝ) (i : Fin 3) (q : Triple) :=
  t^2 * cos (q (i+1)) * cos (q (i+2)) *
  (((sin (q i))^2 + even q * cos (q i)) * M t q -
    4 * even q * (sin (q i))^2 * (even q + t^2 * cos (q i))) / M t q ^ 3

lemma flux_diff (ht : 0 < t) (i : Fin 3) : Differentiable ℝ (flux t i) := by
  unfold flux
  have m : Differentiable ℝ (fun q => M t q ^ 2) := by unfold M even B sq sine; fun_prop
  simp only [div_eq_mul_inv]
  exact Differentiable.mul (by unfold even; fun_prop) (m.inv fun q => (pow_pos (positive q ht) _).ne')

lemma rate_sum (t : ℝ) (q : Triple) : ∑ i, localRate t i q = rate t q := by
  rw [Fin.sum_univ_three]
  simp only [localRate,rate,← add_div]
  congr 1
  simp only [show (0:Fin 3)+1=1 by decide,show (0:Fin 3)+2=2 by decide,
    show (1:Fin 3)+1=2 by decide,show (1:Fin 3)+2=0 by decide,
    show (2:Fin 3)+1=0 by decide,show (2:Fin 3)+2=1 by decide,M,B,sq,sine,J,jac,cosine]
  ring

lemma axis_even (q : Triple) (i : Fin 3) :
    even q = 2 - cos (q i) - cos (q (i+1)) - cos (q (i+2)) := by
  have r : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  rcases r with rfl|rfl|rfl <;> simp [even,
    show (1:Fin 3)+1=2 by decide,show (1:Fin 3)+2=0 by decide,
    show (2:Fin 3)+1=0 by decide,show (2:Fin 3)+2=1 by decide] <;> ring

lemma axis_B (q : Triple) (i : Fin 3) :
    B q = sin (q i)^2 + sin (q (i+1))^2 + sin (q (i+2))^2 := by
  have r : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  rcases r with rfl|rfl|rfl <;> simp [B,sq,sine,
    show (1:Fin 3)+1=2 by decide,show (1:Fin 3)+2=0 by decide,
    show (2:Fin 3)+1=0 by decide,show (2:Fin 3)+2=1 by decide] <;> ring

lemma flux_partial (ht : 0 < t) (i : Fin 3) (q : Triple) :
    fderiv ℝ (flux t i) q (Pi.single i 1) = localRate t i q := by
  let v : Triple := Pi.single i 1
  let path := fun s : ℝ => q + s • v
  have p : HasDerivAt path v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add q
  have e : path 0 = q := by simp [path]
  have d := ((flux_diff ht i) (path 0)).hasFDerivAt.comp_hasDerivAt (0:ℝ) p
  rw [e] at d
  apply d.unique
  have h1 : i + 1 ≠ i := by fin_cases i <;> decide
  have h2 : i + 2 ≠ i := by fin_cases i <;> decide
  have f : HasDerivAt (fun s => path s i) 1 0 := by
    simpa [path,v] using (hasDerivAt_id' (0:ℝ)).const_add (q i)
  have u : HasDerivAt (fun s => even (path s)) (sin (q i)) 0 := by
    simp_rw [axis_even _ i]
    simpa [path,v,h1,h2] using
      (((f.cos.const_sub 2).sub_const (cos (q (i+1)))).sub_const (cos (q (i+2))))
  have w : HasDerivAt (fun s => B (path s)) (2*sin (q i)*cos (q i)) 0 := by
    simp_rw [axis_B _ i]
    simpa [path,v,h1,h2] using
      (((f.sin.pow 2).add_const (sin (q (i+1))^2)).add_const (sin (q (i+2))^2))
  have m : HasDerivAt (fun s => M t (path s)) (2*even q*sin (q i)+t^2*(2*sin (q i)*cos (q i))) 0 := by
    simpa [M,e] using! (u.pow 2).add (w.const_mul (t^2))
  have a := ((((u.const_mul (t^2)).mul f.sin).mul_const (cos (q (i+1)))).mul_const
    (cos (q (i+2)))).div (m.pow 2) (by simp [e,(positive q ht).ne'])
  convert a using 1 <;> try rfl
  · funext s
    simp [flux,path,v,h1,h2]
  · rw [localRate]
    simp only [Pi.pow_apply,Pi.mul_apply,e]
    have h := (positive q ht).ne'
    push_cast
    field_simp
    ring

#print axioms flux_partial
#print axioms rate_sum

end YMCS.Terminal.Band.Scale
end
