import WardKernel
/-!
# Periodic Ward equations with the zero momentum removed
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature

open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Torus
variable {L : ℕ+} (l : Fin 3)

lemma periodic_lap (f : Point L → ℂ) :
    lap (stepVec L) f = laplace f := by
  funext x
  rw [lap_eq]
  rfl

lemma sum_diff {A : Type*} [AddCommGroup A] [Fintype A] (v : A) (f : A → ℂ) :
    ∑ x, diff v f x = 0 := by
  simp only [diff, sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight v) f)

lemma sum_lap {A : Type*} [AddCommGroup A] [Fintype A] (u : Fin 3 → A) (f : A → ℂ) :
    ∑ x, lap u f x = 0 := by
  simp only [lap, divg, Pi.add_apply, sum_add_distrib, sum_diff, add_zero]

def periodic (L : ℕ+) (l : Fin 3) : Fin 3 → Point L → ℂ :=
  kernel (stepVec L) l propagator

def impulse (x : Point L) : ℂ := (if x = 0 then 1 else 0) - 1/(L:ℂ)^3

theorem periodic_eq : lap (stepVec L) propagator = impulse := by
  rw [periodic_lap]
  exact funext laplace_green

theorem periodic_sum (i : Fin 3) : ∑ x, periodic L l i x = 0 := by
  simp only [periodic, kernel, Pi.sub_apply, sum_sub_distrib, back, sum_diff, sub_zero]
  by_cases h : i = l
  · simp only [source, h, if_true, sum_lap]
  simp [source,h]

theorem periodic_ward : divg (stepVec L) (periodic L l) = 0 ∧
    adj (stepVec L) (periodic L l) = adj (stepVec L) (source l impulse) := by
  exact ⟨divg_kernel _ _ _, by rw [periodic, adj_kernel, periodic_eq]⟩

theorem periodic_unique (F : Fin 3 → Point L → ℂ)
    (h : divg (stepVec L) F = 0)
    (q : adj (stepVec L) F = adj (stepVec L) (source l impulse))
    (s : ∀ i, ∑ x, F i x = 0) : F = periodic L l := by
  funext i x
  have e : lap (stepVec L) (F i - periodic L l i) = 0 :=
    point_response (stepVec L) impulse propagator F l periodic_eq h q i
  rw [periodic_lap] at e
  exact sub_eq_zero.mp (harmonic (fun y => congrFun e y)
    (by simp only [Pi.sub_apply, sum_sub_distrib, s, periodic_sum, sub_zero]) x)

theorem periodic_trace (L : ℕ+) :
    ∑ i, periodic L i i 0 = 2 * (1 - 1/(L:ℂ)^3) := by
  have e := congrFun (transverse_trace (stepVec L) propagator) 0
  rw [Finset.sum_apply, Pi.mul_apply, periodic_eq, impulse, if_pos rfl] at e
  exact e

#print axioms periodic_lap
#print axioms sum_diff
#print axioms sum_lap
#print axioms periodic_eq
#print axioms periodic_sum
#print axioms periodic_ward
#print axioms periodic_unique
#print axioms periodic_trace

end YMCS.Curvature
