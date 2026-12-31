import ParityHighStage
import ParityCubeComparison
/-!
# Normalization of a complete Schur response in physical clover units
-/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped Classical
namespace YMCS.Curvature.Block.Matching.Average
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Average E)

lemma cov_scale_both (h f : E → ℝ) (a b : ℝ) :
    μ.cov (fun x => a * h x) (fun x => b * f x) = a*b * μ.cov h f := by
  have e : (fun x => a * h x * (b * f x)) = (fun x => a*b * (h x * f x)) :=
    funext fun x => by ring
  rw [cov,cov,e,μ.scale,μ.scale,μ.scale]
  ring

lemma third_scale_all (h f g : E → ℝ) (a b c : ℝ) :
    μ.third (fun x => a*h x) (fun x => b*f x) (fun x => c*g x) = a*b*c * μ.third h f g := by
  have e : (fun x => b*f x * (c*g x)) = (fun x => b*c * (f x * g x)) :=
    funext fun x => by ring
  rw [third,third,e,cov_scale_both,cov_scale_both,cov_scale_both,μ.scale,μ.scale]
  ring
#print axioms third_scale_all
end YMCS.Curvature.Block.Matching.Average

namespace YMCS.Torus.ParityClover.Grid
open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier

lemma scale_quadratic {N : Shape} (A : Fields N) (t : ℝ) :
    Wilson.quadratic N (t • A) = t^2 * Wilson.quadratic N A := by
  simp only [Wilson.quadratic,map_smul,_root_.smul_apply,smul_eq_mul]
  ring

theorem state_cube {b : ℝ} {M : ℕ+} (q : Fin 2 → Site (cube M))
    (R : Route (cube M) b (Schur.wilson (cube M))) :
    Clover.gaussianTerm (L:=M) (q 0) (q 1) = b^3 * (state q).response R.realLaw := by
  rw [Clover.normalized_wilson,← R.wilson_third (Clover.tensor_poly _ _) (Clover.tensor_poly _ _)]
  have t (x : Site (cube M)) (e : Label) :
      (fun A => Clover.tensor (L:=M) x e (Route.scaleCurl M b A)) =
      fun A => b * Clover.leading (N:=cube M) A x e := by
    funext A
    rw [Route.scaleCurl,ContinuousLinearMap.comp_apply,← Clover.mark_eq,Clover.mark]
    change Clover.leading (Real.sqrt b • A) x e = _
    rw [Bare.leading_scale,Real.sq_sqrt R.coupling.le]
  have u : (fun A => Wilson.quadratic (cube M) (Route.scaleField M b A)) =
      fun A => b * Wilson.quadratic (cube M) A := by
    funext A
    change Wilson.quadratic _ (Real.sqrt b • A) = _
    rw [scale_quadratic,Real.sq_sqrt R.coupling.le]
  rw [t,t,u,Average.third_scale_all,state,ResponseState.start_response]
  ring

theorem state_mesh {g L b : ℝ} (m : ℕ+) (j : ℕ) (hL : 0 < L) (hg : 0 < g)
    {N : Shape} {q : Fin 2 → Site N} (e : N = (obs m j hL).grid.sides)
    (f : HEq q (obs m j hL).node) (hb : b = beta g (grid m j hL).a)
    (R : Route N b (Schur.wilson N)) :
    distance L (fraction m) * wilson m j g =
      (b * (gap j:ℝ)^3)^2 * (state q).response R.realLaw := by
  subst N
  obtain rfl := eq_of_heq f
  have c : distance L (fraction m) = (gap j:ℝ) * (grid m j hL).a :=
    (div_eq_iff (grid m j hL).pos.ne').mp (mesh_distance m j hL)
  rw [wilson,Clover.comparison,state_cube (M:=sideIndex m j) (testPoints m j) R]
  have p := (grid m j hL).pos
  have u : distance L (fraction m) * (g * (gap j:ℝ)^5 / 4 * b^3) =
      (b * (gap j:ℝ)^3)^2 := by
    rw [c,hb,beta]
    field_simp
  rw [← mul_assoc,← mul_assoc,mul_assoc (distance L (fraction m)) _ (b^3),u]
  rfl

#print axioms state_cube
#print axioms state_mesh
end YMCS.Torus.ParityClover.Grid
end
