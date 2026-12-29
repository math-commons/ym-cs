import CloverShellOpTransport
/-! Multidirectional signed chessboard inequality for arbitrarily many occupied cells. Each final test on the common cube is estimated separately. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}

variable {E H : ℝ}

set_option maxHeartbeats 600000 in
theorem grid_bound (p : 0 ≤ β) (h : 0 < i) (l : 0 < n)
    (c : 0 ≤ C) (d₀ : 0 ≤ D) (e : 0 ≤ E)
    (a : ThreeCosts β k r i s m d C D E) (b : Grid r i s m d P f n t)
    (q : ∀ g j y, 0 < j → P g j y →
      readout β k (board r i) (fill r i g) ≤
        Real.exp (((2*i:ℕ):ℝ)^3 * (B*y + j*H))) :
    readout β k (dim s m d) f ≤ Real.exp (B*t + n*(H+E+D+C)) := by
  let z := ((2*i:ℕ):ℝ)
  have w : 1 ≤ z := by unfold z; exact_mod_cast (show 1 ≤ 2*i by omega)
  refine across_bound (B:=B) (C:=H+E+D) p h l c a.1 b (d_second _ _ _)
    (d_second s m (span r i)) (by decide : second 1 = 2) ?_
  intro g j y l₁ b₁
  refine weighted_across (W:=z) (B:=B) (C:=H+E) p h l₁ d₀ w a.2.1
    (push_one b₁) (d_first _ _ _) (d_first s (span r i) (span r i))
    (by decide : first 0 = 2) ?_
  intro u j y l₂ b₂
  refine weighted_across (W:=z*z) (B:=B) (C:=H) p h l₂ e (one_le_mul_of_one_le_of_one_le w w)
    a.2.2 (push_zero b₂) rfl (M:=board r i) rfl (by decide : (Equiv.refl Axis) 2 = 2) ?_
  intro v j y l₃ b₃
  obtain ⟨x,⟨u,t,rfl⟩,rfl⟩ := b₃
  rw [show ((2*i:ℕ):ℝ)*(z*z) = ((2*i:ℕ):ℝ)^3 by unfold z; ring]
  exact q u j y l₃ t

end Unpaired

end YMCS.Marked.Shell
end
