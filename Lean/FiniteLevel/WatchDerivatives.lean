import WatchDisk
/-!
# Differentiation with an entire spatial test history left in place
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Watch
open Pulse Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}
variable (e : (N 2).val = n+1)

variable {L : Type} (B : Choices (Plane.Links N) L)
variable (f : Fin (n+1) → L)
open Vacuum.Forest
variable (x : Base N) {c D R : ℝ} {w : ℂ}
def insertWeight (β : ℝ) (k m : ℕ) (s : Sample N) := density β k s.1 * (event e B f s * Pulse.power e x β m s)
def mixedAt (β : ℝ) (k m : ℕ) (w : ℂ) :=
  MarkedIntegral.response (lawSample N) (insertWeight e B f x β k m) (fun s => Pulse.score e x β s) w /
    Z N β k
def mixedMoment (β : ℝ) (k m : ℕ) :=
  (∫ s, density β k s.1 * (event e B f s * (Pulse.score e x β s:ℂ)^m) ∂lawSample N) / Z N β k

lemma first (β : ℝ) (k : ℕ) : generating e B f x β k = mixedAt e B f x β k 0 := by
  funext w
  simp only [generating,transformRaw,mixedAt,MarkedIntegral.response,insertWeight,Pulse.power,pow_zero,mul_one,mul_assoc]

lemma deriv_at (β : ℝ) (k m : ℕ) (w : ℂ) :
    HasDerivAt (mixedAt e B f x β k m) (mixedAt e B f x β k (m+1) w) w := by
  have a : Continuous (fun s : Sample N => (Pulse.score e x β s:ℂ)) :=
    Complex.continuous_ofReal.comp (score_cont e x β)
  have c : Continuous (insertWeight e B f x β k m) :=
    ((density_continuous β k).comp continuous_fst).mul ((event_cont e B f).mul (a.pow m))
  obtain ⟨b,h⟩ := isCompact_univ.exists_bound_of_continuousOn a.continuousOn
  have y : MarkedIntegral.Bounded (fun s => (Pulse.score e x β s:ℂ)) :=
    ⟨a.measurable,_,(norm_nonneg _).trans (h (1,1) (Set.mem_univ _)),
      fun s => h _ (Set.mem_univ _)⟩
  have u := (MarkedIntegral.derivative
    (c.integrable_of_hasCompactSupport (μ:=lawSample N) (.of_compactSpace _)) y w).div_const
      (Z N β k)
  have g : (fun s => insertWeight e B f x β k m s * (Pulse.score e x β s:ℂ)) = insertWeight e B f x β k (m+1) := by
    funext s
    simp only [insertWeight,Pulse.power,pow_succ,mul_assoc]
  rw [g] at u
  exact u

lemma entire (β : ℝ) (k : ℕ) : Differentiable ℂ (generating e B f x β k) := by
  rw [Watch.first]
  exact fun w => (deriv_at e B f x β k 0 w).differentiableAt

lemma derivatives (β : ℝ) (k m : ℕ) :
    iteratedDeriv m (generating e B f x β k) 0 = mixedMoment e B f x β k m := by
  have h : iteratedDeriv m (generating e B f x β k) = mixedAt e B f x β k m := by
    induction m with
    | zero => rw [iteratedDeriv_zero,first]
    | succ m ih =>
      rw [iteratedDeriv_succ,ih]
      exact funext fun w => (deriv_at e B f x β k m w).deriv
  rw [h]
  simp only [mixedAt,MarkedIntegral.response,insertWeight,Pulse.power,mixedMoment,zero_mul,
    Complex.exp_zero,mul_one]

#print axioms deriv_at
#print axioms entire
#print axioms derivatives


end Watch
end YMCS.Torus.WilsonLoop.Time
