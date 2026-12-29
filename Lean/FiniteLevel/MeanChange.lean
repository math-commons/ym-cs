import MeanPatches
/-!
# A joint mean-square estimate in the original signed integral from a patch of given area
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop.Average
open LatticePaths Vacuum Bridge
open YMCS.Marked.FiniteLevel.FiveBox
open SiteCut SiteCut.MomentCap
variable {N : Shape} {d : ℕ} {β : ℝ} {l : ℕ}


variable {A B : Spatial N} {m : ℕ}

lemma Between.symm (u : Between A B m) : Between B A m := by
  obtain ⟨f,g,h,j,p⟩ := u
  exact ⟨g,f,j,h,p.flip⟩

lemma Between.integral (u : Between A B m) (e : (N 2).val = Wall.twice d + 1)
    (a : Ready N β (l:ℤ) 0 0) :
    (∫ X, ‖A.eval X - B.eval X‖^2 ∂(law e a)) ≤ (m:ℝ)^2 * (2 * motion β 4) := by
  obtain ⟨f,g,h,j,p⟩ := u
  have y : 0 ≤ (metric (law e a)).d f g := lpNorm_nonneg
  have z := pow_le_pow_left₀ y (p.bound e a) 2
  rw [square,mul_pow,Real.sq_sqrt (pos_motion e a)] at z
  refine le_trans ?_ z
  have cont : Continuous (fun X => op.d (f X) (g X)) :=
    ((continuous_subtype_val.comp f.continuous).sub
      (continuous_subtype_val.comp g.continuous)).norm
  refine integral_mono (((A.cont.sub B.cont).norm.pow 2).integrable_of_hasCompactSupport
    (.of_compactSpace _)) ((cont.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun X => pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  rw [← h,← j]
  exact trace_bound _ _ _

theorem Between.mean (u : Between A B m) (a : Ready N β (l:ℤ) 0 0) :
    ‖expectation β l (fun U => (↑(‖A.value U - B.value U‖^2) : ℂ))‖ ≤
      (m:ℝ)^2 * (2 * motion β 4) := by
  obtain ⟨d,e⟩ := even_time a.even
  let f (X : Plane.Links N) := ‖A.eval X - B.eval X‖^2
  have cf : Continuous f := (A.cont.sub B.cont).norm.pow 2
  have z := marginal_eq e l β a.even a.beta.le (f:=fun X => (f X : ℂ))
    (Complex.continuous_ofReal.comp cf)
  rw [integral_complex_ofReal] at z
  simp only [f,A.actual,B.actual] at z
  rw [z,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  exact u.integral e a

#print axioms Between.symm
#print axioms Between.integral
#print axioms Between.mean

end YMCS.Torus.WilsonLoop.Average
