import ParityPolarClosure
/-!
# Gaussian blocking preserves the degree of the pair and triple
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace YMCS.Curvature.Block.Matching
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
variable {h f g : E → ℝ} (L : F →L[ℝ] E) (H : Z →L[ℝ] E)
open Average

omit [NormedSpace ℝ E] in
lemma QuadraticPart.restore {k : E → ℝ} (q : QuadraticPart k) (e : ∀ x, f x - f 0 = k x) :
    QuadraticPart f := by
  intro x y
  linarith only [q x y,e (x+y),e (x-y),e x,e y,e 0]

theorem pair_difference (p : Poly f) (q : QuadraticPart f)
    (r : Poly g) (s : QuadraticPart g) (y : F) :
    (Stage.gaussian L H).pair f g y - (Stage.gaussian L H).pair f g 0 =
      (pushed H 0).eval (mixed f g (L y)) := by
  simpa only [Stage.pair,Stage.gaussian,map_zero] using cov_shift H (L y) p q r s

theorem triple_difference (b : Poly h) (c : QuadraticPart h) (p : Poly f) (q : QuadraticPart f)
    (r : Poly g) (s : QuadraticPart g) (y : F) :
    (Stage.gaussian L H).triple h f g y - (Stage.gaussian L H).triple h f g 0 =
      (pushed H 0).insertion h f g (L y) + (pushed H 0).insertion f h g (L y) +
      (pushed H 0).insertion g h f (L y) := by
  simpa only [Stage.triple,Stage.gaussian,map_zero] using third_shift H (L y) b c p q r s

theorem quadratic_cov (p : Poly f) (q : QuadraticPart f) (r : Poly g) (s : QuadraticPart g) :
    QuadraticPart ((Stage.gaussian L H).pair f g) :=
  (((pushed H 0).quadratic_pair p q r s).pull L).restore (pair_difference L H p q r s)

theorem quadratic_third (b : Poly h) (c : QuadraticPart h) (p : Poly f) (q : QuadraticPart f)
    (r : Poly g) (s : QuadraticPart g) :
    QuadraticPart ((Stage.gaussian L H).triple h f g) := by
  let m := pushed H 0
  have x := m.quadratic_insertion b p q r s
  have y := m.quadratic_insertion p b c r s
  have z := m.quadratic_insertion r b c p q
  exact (((x.add y).add z).pull L).restore (triple_difference L H b c p q r s)

#print axioms pair_difference
#print axioms triple_difference
#print axioms quadratic_cov
#print axioms quadratic_third
end YMCS.Curvature.Block.Matching
end
