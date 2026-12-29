import FlightGauge
open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree.Layers
noncomputable section
variable {N : Shape}
variable {S H L E A B C : Kernel N}

variable {P : Kernel N} {m : ℕ}

open Cells
variable {l : ℕ+} {M : Shape} {i j : Axis}

variable {k : Axis} (U : Field (fine l M))

namespace Leg
variable (z : Leg l M)


lemma time_gauge (g : Frames (fine l M)) (u : ℝ) :
    z.atTime (rotate g U) u = framed g (z.atTime U u) := by
  have d : framed g z.D = z.D := by
    obtain ⟨f,p⟩ := z.idle
    rw [p,screen_frame]
  have p : framed g z.pivot = z.pivot := screen_frame (fun x => phase l M z.i x = 0) g
  simp only [atTime,pad,interp,wide,longitudinal,frame_plus,frame_minus,frame_scale,
    kernel_rotate,framed_one,framed_mul,framed_pow,p,d]
end Leg
end
end YMCS.Torus.WilsonFree.Layers
