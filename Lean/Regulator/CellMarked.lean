import CellGrid
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Bridge
open scoped ComplexOrder MatrixOrder
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]

namespace Chart
open Strip
variable {r j k : ℕ} {d e : Axis}

open Vacuum.Forest.Coupling Vacuum.Comparison
variable {β : ℝ} {K : ℤ} {s a b : ℕ} {f : Probe}


open YMCS.StripPrice.Cut

def reflected (r : ℕ) (f : Probe) := expand r 2 1 (expand r 0 1 (expand r 1 1 f))

def terminal (β : ℝ) (K : ℤ) (j r : ℕ) (f : Probe) :=
  cost β K j (2*(r+1)) (2*(r+1)) (2*(r+1)) f

namespace System
variable (T : System β K j r)

theorem occupied (a b : ℕ) (g : 2*(r+1) ≤ s) (z : block r 2 f) :
    ∃ A, T.W.tested (units r s) (units r a) (units r b) (cost β K j s a b f) A ∧
      ∀ i, 0 < i → sewn A i = cost β K j (span r i) a b (expand r 2 i f) := by
  obtain ⟨A,y,q⟩ := (T.heat a b).2 r f z
  refine ⟨A,⟨s-(r+1),by omega,gap g,?_⟩,q⟩
  rw [y _ (by omega),Complex.norm_real,Real.norm_eq_abs]
  exact le_abs_self _

theorem return_trip {q : ℝ} (bound : terminal β K j r (reflected r f) ≤ q) (z : ∀ d, block r d f)
    (i k : ℕ) (u : 0 < i) (v : 0 < k)
    (D : WilsonSlice.Mat (T.W.heat (units r (span r i)) (units r (span r k))).J)
    (m : sewn D 1 =
      cost β K j (span r 1) (span r i) (span r k)
        (expand r 2 1 (last r k (repeatX r i f)))) :
    Turn D i k q := by
  have y := ((after_first z i).1).next (by decide : (1:Axis) ≠ 2) 1
  have t := ((z 2).next (by decide : (1:Axis) ≠ 2) 1).next (by decide : (0:Axis) ≠ 2) 1
  obtain ⟨Y,_,y₁⟩ := (T.heat (span r i) (2*(r+1))).2 r _ y
  obtain ⟨Z,_,z₁⟩ := (T.heat (2*(r+1)) (2*(r+1))).2 r _ t
  refine ⟨_,_,Y,Z,?_,?_,?_⟩
  · rw [m,y₁ k v,show span r 1 = 2*(r+1) by simp [span],back_second]
    rfl
  · rw [y₁ 1 (by decide),z₁ i u,mul_one]
    exact back_first _ _
  · rw [z₁ 1 (by decide),mul_one]
    exact bound

end System

end Chart

end Bridge

end
end YMCS.Torus
