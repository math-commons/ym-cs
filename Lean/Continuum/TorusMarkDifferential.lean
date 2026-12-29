import TorusMarkSlope
/-! Physical minus reference, varying the Wilson coupling by a common factor t. -/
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

def balance (r : Mesh 1) (k : ℤ) (t : ℝ) :=
  Real.log (Z r.sides (beta 1 r.a * t) k).re -
    volumeRatio r * Real.log (Z (cube r.ref) (beta 1 r.a * t) k).re

def drive (r : Mesh 1) (k : ℤ) (t : ℝ) :=
  beta 1 r.a * slope r.sides k (beta 1 r.a * t) -
    volumeRatio r * (beta 1 r.a * slope (cube r.ref) k (beta 1 r.a * t))

lemma beta_pos (r : Mesh 1) : 0 < beta 1 r.a := by have := r.pos; unfold beta; positivity

theorem differential (r : Mesh 1) (k : ℤ) {t : ℝ} (h : 0 < t) :
    HasDerivAt (balance r k) (drive r k t) t := by
  have e (N : Shape) : HasDerivAt (fun x => Real.log (Z N (beta 1 r.a * x) k).re)
      (beta 1 r.a * slope N k (beta 1 r.a * t)) t := by
    have d := (logarithmic N k (mul_pos (beta_pos r) h).le).comp t
      ((hasDerivAt_id' t).const_mul (beta 1 r.a))
    rw [mul_one,mul_comm] at d
    exact d
  exact (e _).sub ((e _).const_mul _)

lemma drive_cont (r : Mesh 1) (k : ℤ) {t : ℝ} (h : 0 < t) :
    ContinuousAt (drive r k) t := by
  have f (N : Shape) : ContinuousAt (fun x => beta 1 r.a * slope N k (beta 1 r.a * x)) t :=
    continuousAt_const.mul ((slope_cont N k (mul_pos (beta_pos r) h)).comp
      (continuousAt_const.mul continuousAt_id))
  exact (f _).sub (continuousAt_const.mul (f _))

end YMCS.Marked.Stencil
end
