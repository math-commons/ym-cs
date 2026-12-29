import WardHodge
/-!
# Transverse source response and its exact contact normalization
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature

variable {A : Type*} [AddCommGroup A] (u : Fin 3 → A)
variable (f g : A → ℂ) (F : Fin 3 → A → ℂ)
variable (l : Fin 3)

def source (l : Fin 3) (s : A → ℂ) (i : Fin 3) := if i = l then s else 0

def kernel (l : Fin 3) (g : A → ℂ) : Fin 3 → A → ℂ :=
  source l (lap u g) - back u (diff (u l) g)

lemma divg_source : divg u (source l f) = diff (u l) f := by
  fin_cases l <;> simp [divg, source]

theorem divg_kernel : divg u (kernel u l g) = 0 := by
  rw [kernel, divg_sub, divg_source, ← lap_comm]
  exact sub_self _

theorem adj_kernel : adj u (kernel u l g) = adj u (source l (lap u g)) := by
  rw [kernel, adj_sub, adj_back, sub_zero]

theorem point_response (h : lap u g = f) (d : divg u F = 0)
    (q : adj u F = adj u (source l f)) (i : Fin 3) :
    lap u (F i - kernel u l g i) = 0 := by
  apply harmonic_difference
  · rw [divg_kernel, d]
  · rw [adj_kernel, h, q]

theorem transverse_trace :
    ∑ i : Fin 3, kernel u i g i = 2 * lap u g := by
  have e : ∀ i : Fin 3, kernel u i g i = lap u g - diff (u i) (diff (-u i) g) := by
    intro i
    simp only [kernel, source, back, Pi.sub_apply, if_true, diff_comm (-u i)]
  simp_rw [e]
  rw [Fin.sum_univ_three]
  simp only [lap, divg, back, two_mul]
  abel

theorem contact (x : A) (h : lap u g x = 1)
    (q : ∀ i : Fin 3, kernel u i g i x = kernel u l g l x) :
    kernel u l g l x = 2/3 := by
  have t := congrFun (transverse_trace u g) x
  rw [Finset.sum_apply, Pi.mul_apply, h] at t
  simp only [q, Fin.sum_univ_three] at t
  change _ = 2 * (1 : ℂ) at t
  linear_combination t/3

#print axioms divg_source
#print axioms divg_kernel
#print axioms adj_kernel
#print axioms point_response
#print axioms transverse_trace
#print axioms contact

end YMCS.Curvature
