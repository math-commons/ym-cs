import LocalJetMixed
/-!
# Extracting the two tags successively on the unit polydisk
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Jet

open YMCS.MarkedIntegral MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {W A B : Ω → ℂ}
variable {M : Type} (i j : M → ℕ) (c : M → ℂ)

variable (w : Integrable W ν) (a : Bounded A) (b : Bounded B)
  (nz : ∀ y : ℂ, ‖y‖ ≤ 1 → (∫ x, weightB W B y x ∂ν) ≠ 0)
  (s : Summable (fun m => ‖c m‖))
  (r : ∀ y : ℂ, ‖y‖ ≤ 1 → ∀ z : ℂ, ‖z‖ ≤ 1 →
    HasSum (fun m => z^i m * (y^j m * c m))
      (Complex.log (response ν (weightB W B y) A z / ∫ x, weightB W B y x ∂ν)))

include w a b nz s r

theorem once (y : ℂ) (h : ‖y‖ ≤ 1) :
    HasSum (fun m => y^j m * LinearTag.one i c m) (tiltMean ν (weightB W B y) A) := by
  have u : Summable (fun m => ‖y^j m * c m‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) s
    rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h)
  have t : Integrable (weightB W B y) ν := times w (weight b y)
  have e : (fun m => y^j m * LinearTag.one i c m) =
      LinearTag.one i (fun m => y^j m * c m) := by
    funext m
    simp [LinearTag.one,mul_ite]
  rw [e]
  exact LinearTag.insert i _ t a (nz y h) u (r y h)

theorem tagged_covariance : HasSum (two i j c) (connected ν W A B) := by
  have u : Summable (fun m => ‖LinearTag.one i c m‖) := Summable.of_nonneg_of_le
    (fun _ => norm_nonneg _) (LinearTag.small i c) s
  have z : (∫ x, W x ∂ν) ≠ 0 := by
    simpa [weightB] using nz 0 (by simp)
  have e := (LinearTag.linear j (LinearTag.one i c) u
    (once i j c w a b nz s r)).unique (connected_derivative w a b z)
  have f : LinearTag.one j (LinearTag.one i c) = two i j c := by
    funext m
    unfold two LinearTag.one
    split_ifs <;> first | rfl | tauto
  rw [f] at e
  rw [← e]
  exact (Summable.of_norm_bounded s (discard i j c)).hasSum

#print axioms once
#print axioms tagged_covariance

end YMCS.Curvature.Jet
