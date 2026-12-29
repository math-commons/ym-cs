import TorusMarkDirection
/-! The exact signed, reference-subtracted first test, split into the scalar slope, anisotropy and clover correction. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Stencil
open Torus Torus.Rigid Cyclic
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (halfTrace half_bounds trace_pair continuous_half)
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open Torus.Vacuum.Forest
variable {s c α P : ℝ} {m : ℕ}
variable {I : Type*} {F : Filter I} {r : I → Mesh 1} {L : Period}
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (half_conj)
open YMCS.MarkedIntegral

def remainder (k : ℤ) (r : Mesh 1) :=
  strain r.sides k (beta 1 r.a) + cost r.sides k (beta 1 r.a) -
    volumeRatio r * cost (cube r.ref) k (beta 1 r.a)

theorem first_identity (k : ℤ) (r : Mesh 1) :
    3 * (∏ i, lengths r i) * firstReal k r + remainder k r = -2 * drive r k 1 := by
  let b := beta 1 r.a
  have y := oriented (cube r.ref) k b
  rw [cube_strain,add_zero] at y
  have f := congrArg (volumeRatio r * ·) y
  rw [mul_add,← mul_assoc,← mul_assoc,mul_comm (volumeRatio r) 3,mul_assoc 3,
    cube_vol] at f
  have p := r.pos
  have z : (∏ i, lengths r i) * firstReal k r =
      Fintype.card (Site r.sides) * (axial r.sides k b - axial (cube r.ref) k b) := by
    rw [box_vol,firstReal]
    change _ * r.a^3 * ((axial r.sides k b - axial (cube r.ref) k b) / r.a^3) = _
    field_simp
  rw [mul_assoc 3,z,remainder,drive,mul_one]
  change 3 * _ + (strain r.sides k b + cost r.sides k b -
    volumeRatio r * cost (cube r.ref) k b) =
    -2 * (b * slope r.sides k b - volumeRatio r * (b * slope (cube r.ref) k b))
  linear_combination oriented r.sides k b - f

end YMCS.Marked.Stencil
end
