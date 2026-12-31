import ParityFieldInsertion
/-!
# All three terms put the phase perturbation inside a single displacement
-/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped Classical RealInnerProductSpace
namespace YMCS.Curvature.Block.Matching
open InnerProductSpace Jet.Response
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
variable {f g h j : E → ℝ} (H : Z →L[ℝ] E)


omit [MeasurableSpace Z] [BorelSpace Z] in
theorem cross_both (p : QuadPoly h) (a b : ℝ) (x y : E) :
    crossTerm h (a • x) (b • y) = a * (b * crossTerm h x y) := by
  rw [cross_symm,← cross_linear p.1 p.2 _ (a • x),map_smul,smul_eq_mul,cross_linear,cross_symm]
  exact congrArg (a * ·) (map_smul (crossLinear p.1 p.2 x) b y)

omit [MeasurableSpace Z] [BorelSpace Z] in
lemma exchange_change {d : E → ℝ} (e : ∀ z, j z = h z + d z)
    (p : QuadPoly h) (p' : QuadPoly j) (t : QuadPoly d) (q : QuadPoly f)
    (x y : E) :
    crossTerm f (kick H p' x) y - crossTerm f (kick H p x) y = crossTerm f y (kick H t x) := by
  rw [cross_symm f _ y,cross_symm f _ y,kick_exchange H q p',kick_exchange H q p,
    kick_exchange H q t]
  simp only [crossTerm,e]
  ring

theorem triple_change {d : E → ℝ} (L : F →L[ℝ] E) (e : ∀ z, j z = h z + d z)
    (p : QuadPoly h) (p' : QuadPoly j) (t : QuadPoly d) (q : QuadPoly f)
    (r : QuadPoly g) (A : F) (a : ℝ) :
    let K := Stage.gaussian L H
    let x := L A
    let B := a • kick H q x
    let C := a • kick H r x
    a^2 * ((K.triple j f g A - K.triple j f g 0) - (K.triple h f g A - K.triple h f g 0)) =
      a * crossTerm f x (kick H t C) + a * crossTerm f C (kick H t x) +
        a * crossTerm g B (kick H t x) := by
  have w (x y : E) : crossTerm j x y - crossTerm h x y = crossTerm d x y := by
    simp only [crossTerm,e]
    ring
  have b {k : E → ℝ} (u : QuadPoly k) (x y : E) :
      crossTerm k (a • x) y = a * crossTerm k x y := by
    simpa using cross_both u a 1 x y
  have h₀ (x y : E) : crossTerm f x (kick H t (a • y)) =
      a * crossTerm d (kick H q x) y := by
    rw [kick_exchange H q t,b t,cross_symm]
  dsimp only
  rw [triple_kick H L p' q r,triple_kick H L p q r,
    add_sub_add_comm,add_sub_add_comm,w,exchange_change H e p p' t q,exchange_change H e p p' t r,
    h₀,b q,b r]
  ring

#print axioms cross_both
#print axioms exchange_change
#print axioms triple_change
end YMCS.Curvature.Block.Matching
end
