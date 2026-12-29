import LevelStationDensity
/-!
# Matching the actual tilt and real Gaussian at the initial endpoint
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Station
open YMCS.Torus YMCS.Torus.Vacuum
open Cut
variable {ι α γ : Type} {r C η : ℝ} {u v : ι → Colour.Triple}
  {hr : 0 < r}
variable [Fintype ι] (T : Blocks ι α r) (s : Small u v r C η)
variable [Fintype α]
def realIn (x : ι → Colour.Triple) (i : ι) := Cut.inject (x i)

def field (q Y : ι → Cut.Space) := ∑ i, Cut.dot (q i) (Y i)

lemma complete (q Y : ι → Cut.Space) : field q Y - energy Y = energy q - energy (Y-q) := by
  simp only [field,energy,← sum_sub_distrib,Pi.sub_apply,Cut.complete]

open Slice Forest Comparison.Window Angular

variable {l : ℕ+} {M : Shape} {x : Modes l M}

lemma gaussian (x : Modes l M) :
    (damp x : ℂ) = Complex.exp (-energy (realIn x)) := by
  unfold energy damp YMCS.Triple.g
  rw [← Real.exp_sum,Complex.ofReal_exp]
  congr 1
  rw [← sum_neg_distrib,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [realIn,real_quad,neg_div,Complex.ofReal_neg]

lemma weight_eq (D : Modes l M → ℂ) (x : Modes l M) :
    Bend.weight D x = Complex.exp (D x - energy (realIn x)) := by
  rw [Bend.weight,Complex.real_smul,gaussian,sub_eq_add_neg,Complex.exp_add,mul_comm]

variable (U : Blocks (Free l M) α r) {q : Free l M → Cut.Space} {c : ℂ}
    {D : Modes l M → ℂ}

theorem start (eq : D x = c + field q (realIn x) + mass U (realIn x - q)) :
    density U q c (realIn x) = Bend.weight D x := by
  rw [density,exponent,weight_eq,eq,add_sub_assoc,← complete]
  congr 1
  ring

#print axioms weight_eq
#print axioms start

end Station

end YMCS.Level.PureGuard
