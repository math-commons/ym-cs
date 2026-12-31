import ParityPolarStage
/-!
# Closure of the seven Gaussian fields under one exact Schur step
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

namespace ResponseState

structure Quadratic (u : ResponseState E) : Prop where
  h : QuadraticPart u.H
  x : QuadraticPart u.X
  y : QuadraticPart u.Y
  xy : QuadraticPart u.XY
  hx : QuadraticPart u.HX
  hy : QuadraticPart u.HY
  hxy : QuadraticPart u.HXY

theorem quadratic_start (b : Poly h) (c : QuadraticPart h)
    (p : Poly f) (q : QuadraticPart f) (r : Poly g) (s : QuadraticPart g) :
    (start b p r).Quadratic := by
  have z : QuadraticPart (fun _ : E => (0:ℝ)) := by intro x y; ring
  exact ⟨c,q,s,z,z,z,z⟩

theorem Quadratic.advance {u : ResponseState E} (a : u.Quadratic) :
    (u.advance (Stage.gaussian L H)).Quadratic := by
  have xy := (quadratic_next L H u.xy a.xy).add (quadratic_cov L H u.x a.x u.y a.y)
  have hx := (quadratic_next L H u.hx a.hx).add (quadratic_cov L H u.h a.h u.x a.x)
  have hy := (quadratic_next L H u.hy a.hy).add (quadratic_cov L H u.h a.h u.y a.y)
  have t := quadratic_third L H u.h a.h u.x a.x u.y a.y
  have i := quadratic_cov L H u.h a.h u.xy a.xy
  have j := quadratic_cov L H u.x a.x u.hy a.hy
  have k := quadratic_cov L H u.y a.y u.hx a.hx
  have d := (((t.add i).add j).add k).add (quadratic_next L H u.hxy a.hxy)
  exact ⟨quadratic_next L H u.h a.h,quadratic_next L H u.x a.x,
    quadratic_next L H u.y a.y,xy.offset _,hx,hy,d.offset _⟩

#print axioms quadratic_start
#print axioms Quadratic.advance
end ResponseState
end YMCS.Curvature.Block.Matching
end
