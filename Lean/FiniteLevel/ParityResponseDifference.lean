import ParityCenteredProduct
/-!
# Exact first-variation difference with two common marks

The phase difference tests the full signed real susceptibility.
The inherited pair difference is tested against the Gaussian phase.
Both mixed mark errors and the mixed pair error remain inside
the same integral. This identity needs no linearization remainder.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace YMCS.Curvature.Block.Matching
open YMCS.Curvature.Jet.Response

open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
namespace ResponseFields
open Integrates
variable (u v : ResponseFields Ω)

structure Moments (u : ResponseFields Ω) (μ : Measure Ω) : Prop where
  h : Integrable u.H μ
  x : Integrable u.X μ
  y : Integrable u.Y μ
  xy : Integrable u.XY μ
  hx : Integrable u.HX μ
  hy : Integrable u.HY μ
  hxy : Integrable u.HXY μ
  h_x : Integrable (fun z => u.H z * u.X z) μ
  h_y : Integrable (fun z => u.H z * u.Y z) μ
  x_y : Integrable (fun z => u.X z * u.Y z) μ
  h_x_y : Integrable (fun z => u.H z * (u.X z * u.Y z)) μ
  h_xy : Integrable (fun z => u.H z * u.XY z) μ
  x_hy : Integrable (fun z => u.X z * u.HY z) μ
  y_hx : Integrable (fun z => u.Y z * u.HX z) μ

def susceptibility (μ : Measure Ω) (z : Ω) :=
  centered μ u.X z * centered μ u.Y z + u.XY z

def density (μ : Measure Ω) (z : Ω) :=
  centered μ u.H z * u.susceptibility μ z +
    centered μ u.X z * u.HY z + centered μ u.Y z * u.HX z + u.HXY z

def difference (μ : Measure Ω) (z : Ω) :=
  (centered μ u.H z - centered μ v.H z) * u.susceptibility μ z +
    centered μ v.H z * (u.XY z - v.XY z) +
    centered μ u.X z * (u.HY z - v.HY z) +
    centered μ u.Y z * (u.HX z - v.HX z) + (u.HXY z - v.HXY z)

theorem difference_eq (hx : u.X = v.X) (hy : u.Y = v.Y) (z : Ω) :
    u.difference v μ z = u.density μ z - v.density μ z := by
  rw [difference,density,density,susceptibility,susceptibility,hx,hy]
  ring

variable {u v} [IsProbabilityMeasure μ]

theorem Moments.density (d : u.Moments μ) :
    Integrates μ (u.density μ) (u.read μ) := by
  have h := triple d.h d.x d.y d.h_x d.h_y d.x_y d.h_x_y
  unfold ResponseFields.density susceptibility read
  simp only [mul_add]
  exact ((((h.add (pair d.xy d.h_xy)).add (pair d.hy d.x_hy)).add
    (pair d.hx d.y_hx)).add ⟨d.hxy,rfl⟩)

theorem Moments.difference (a : u.Moments μ) (b : v.Moments μ)
    (hx : u.X = v.X) (hy : u.Y = v.Y) :
    Integrates μ (u.difference v μ) (u.read μ - v.read μ) := by
  rw [show u.difference v μ = _ from funext (u.difference_eq (μ:=μ) v hx hy)]
  exact a.density.sub b.density

#print axioms difference_eq
#print axioms Moments.density
#print axioms Moments.difference
end ResponseFields
end YMCS.Curvature.Block.Matching
end
