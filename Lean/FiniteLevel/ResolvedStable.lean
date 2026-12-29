import ResolvedMoving
import ResolvedUniform
/-!
# One finite set of Wilson powers detects a prescribed family across a whole compact band
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Resolved

open YMCS.Torus YMCS.Torus.Vacuum MeasureTheory Filter Real
open scoped Topology
variable {N : Shape}

open Polynomial
variable {f : Field N → ℝ} {d : Field N → ℂ} {P Q : ℂ[X]} {C₀ : ℝ}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step
variable {l : ℕ+} {k : ℤ} {τ F V L B : ℝ}


variable {ι : Type} [Fintype ι]

theorem stable (g : Canonical.Family l τ k V) (u : 0 < L) (w : 0 < B)
    (h : Continuous f) (z : Nonatomic f) {e : ι → ℕ} (v : Function.Injective e) (s : ℕ) :
    ∃ m : ℕ, ∀ n ≥ m, ∀ F ∈ band N V L B, ∀ c : ι → ℂ, ‖c‖ = 1 →
      ∃ j ≤ m, 1 / ((m : ℝ) + 1) < ‖∑ i, c i * pair l τ k F f s (e i) j n‖ := by
  apply uniform_detection (compact N V B u)
    (a := fun n x i j => pair l τ k x f s (e i) j n)
    (b := fun x => row f (limitValue l τ k N x) s ∘ e)
  · intro F x n a b d t i j
    have r (m : ℕ) := moving_probe g u w (value_cont h (X^m)) a b d t
    exact (r _).sub ((r _).mul (r _))
  intro F a
  exact ((observe g a.2.1 a.2.2 h z).independent s).comp e v

theorem stable_face (g : Canonical.Family l τ k V) (u : 0 < L) (w : 0 < B)
    (x : Site N) {i j : Axis} (a : i ≠ j) (d : 1 < (N j).val) (r s : ℕ) :
    ∃ m : ℕ, ∀ n ≥ m, ∀ F ∈ band N V L B, ∀ c : Fin r → ℂ, ‖c‖ = 1 →
      ∃ b ≤ m, 1 / ((m : ℝ) + 1) <
        ‖∑ p, c p * pair l τ k F (plaquette x i j) s p.val b n‖ :=
  stable g u w (scalar_cont.comp (face_continuous _ _ _)) (diffuse x a d) Fin.val_injective s

#print axioms stable
#print axioms stable_face

end YMCS.Resolved
