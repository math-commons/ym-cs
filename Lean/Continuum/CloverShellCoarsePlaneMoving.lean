import CloverShellCoarsePlanePrice
import CloverShellLayoutArms
/-! The two transverse costs and the empty correction are uniformly finite along arbitrary physical rectangles. -/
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
variable (S T A E : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L))

theorem plane_moving (l n : ℕ) (p : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ q : Mesh 1 in approach thermalNode L,
      PlanePrice (beta 1 q.a) l n (blocks δ q) (A.len q) (E.len q) B := by
  let U := commonArm (radius n) L p
  obtain ⟨C,c,x⟩ := admits_arm E A U p l (radius n)
  obtain ⟨D,d,y⟩ := admits_arm A U U p l (radius n)
  obtain ⟨K,e,z⟩ := bound_arm (commonArm 0 L p) U A E l
  obtain ⟨H,f,w⟩ := cube_tilts 0
  have g := overhead_pos l n f
  refine ⟨overhead l n H+D+C+K+1,by positivity,?_⟩
  filter_upwards [x,y,z,log_fit (r:=id) (spacing L) p,
    (large_beta (r:=id) (spacing L)).eventually w] with o a b u v t
  have := blocks_pos δ o
  rw [zero_arm] at u
  exact plane_price (beta_pos o) (blocks_pos δ o) c.le d.le e.le f a b
    ((le_abs_self _).trans u) (t _ (by positivity)).1 v
end Unpaired

end YMCS.Marked.Shell
end
