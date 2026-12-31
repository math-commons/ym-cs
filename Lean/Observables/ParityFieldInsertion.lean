import ParityFieldNorm
/-!
# A conditional third-cumulant difference as three displacements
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


def kick (p : QuadPoly f) (A : E) := H (projected H p A)

omit [MeasurableSpace Z] [BorelSpace Z] in
theorem kick_exchange (p : QuadPoly f) (q : QuadPoly g) (A B : E) :
    crossTerm f A (kick H q B) = crossTerm g B (kick H p A) := by
  rw [kick,kick,← projection_pair H p,← projection_pair H q,real_inner_comm]

theorem insert_kick (p : QuadPoly h) (q : QuadPoly f) (r : QuadPoly g) (A : E) :
    (Average.pushed H 0).insertion h f g A =
      crossTerm h (kick H q A) (kick H r A) := by
  have w := cross_cov (p.pull H).1 (p.pull H).2 (projected H q A) (projected H r A)
  simp only [projection_pair,crossTerm,map_add,map_zero] at w
  refine Eq.trans ?_ w
  simp only [Average.insertion,Average.cov,Average.pushed,Average.mixed,cov,zero_add]
  congr 1
  · apply integral_congr_ae
    filter_upwards with y
    exact mul_comm _ _
  exact mul_comm _ _

theorem triple_kick (L : F →L[ℝ] E) (p : QuadPoly h) (q : QuadPoly f) (r : QuadPoly g) (A : F) :
    let K := Stage.gaussian L H
    K.triple h f g A - K.triple h f g 0 =
      crossTerm h (kick H q (L A)) (kick H r (L A)) +
      crossTerm f (kick H p (L A)) (kick H r (L A)) +
      crossTerm g (kick H p (L A)) (kick H q (L A)) := by
  dsimp only
  rw [triple_difference L H p.1 p.2 q.1 q.2 r.1 r.2,
    insert_kick H p q r,insert_kick H q p r,insert_kick H r p q]

#print axioms kick_exchange
#print axioms insert_kick
#print axioms triple_kick
end YMCS.Curvature.Block.Matching
end
