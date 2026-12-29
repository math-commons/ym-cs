import LayerReach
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


lemma radius (u : ℝ) : FiniteRange (z.atTime U u) l.val := by
  have a := one_range (fine l M) (Nat.cast_nonneg (α := ℝ) l.val)
  have b : FiniteRange (z.longitudinal U) l.val :=
    reach_wider (hop_range U z.i) (by exact_mod_cast l.property)
  have c : FiniteRange (z.wide U) l.val :=
    range_diff (range_diff a (reach_wider (pow_range U z.j z.r) (by exact_mod_cast z.rmax)))
      (reach_wider (pow_range U z.k z.t) (by exact_mod_cast z.tmax))
  have f : FiniteRange (z.pivot*z.wide U) l.val :=
    range_mask c (fun x => phase l M z.i x = 0)
  obtain ⟨g,w⟩ := z.idle
  rw [atTime,pad,w,interp,sub_mul 1 z.pivot,one_mul]
  refine range_plus a (range_mask (range_diff (range_plus
    (range_plus (range_diff a b) f) ?_) a) g)
  intro i j h
  rw [Matrix.smul_apply,range_diff c f _ _ h,smul_zero]
end Leg
end
end YMCS.Torus.WilsonFree.Layers
