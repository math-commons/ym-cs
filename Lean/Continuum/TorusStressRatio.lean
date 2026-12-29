import TorusStressSpacing
/-! The cutoff ratio has a limit even for vanishing levels. This formulation uses neither logarithms of zero nor a choice of vacuum vector. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

open Torus.Bridge.Chart
variable {Q : ι → Mesh 1} {N M J K : ι → ℕ}
variable {n m j : ℕ}
open Real Five.Exterior
variable {X : ℕ → ℝ} {A : ι → ℝ} {B : ι → ℕ → ℝ} {Y : ι → ℕ → ℝ}

def relativePower (k : ℤ) (i : ℕ) (q : Mesh 1) :=
  (direct k q i / direct k q 0) ^ (q.sides 2).val

lemma ratio_cancel (k : ℤ) (i : ℕ) (q : Mesh 1) :
    relativePower k i q = unitWeight (thermalList k q) i := by
  change _ = singleList k q i ^ (q.sides 2).val / singleList k q 0 ^ (q.sides 2).val
  rw [list_identity,list_identity,← div_pow,mul_div_mul_left _ _ (exp_pos _).ne']
  rfl

theorem ratio_limit (f : Replicas.Profile k P) (S : Spectrum (rect P))
    (p : 0 < t) (r : 0 < x) (s : 0 < y) (i : ℕ) :
    Tendsto (relativePower k i) (cutFilter x y t)
      (𝓝 (unitWeight (S.L x y) i ^ t)) := by
  have h := S.heat x y r s
  have d := transfer_limit f S p r s
  rw [← normalized h]
  exact ((d.entries i).div (d.entries 0) (rpow_pos_of_pos h.top t).ne').congr
    fun q => (ratio_cancel k i q).symm

lemma ratio_unit (f : Replicas.Profile k P) (S : Spectrum (rect P))
    (r : 0 < x) (s : 0 < y) (i : ℕ) :
    Tendsto (relativePower k i) (cutFilter x y 1)
      (𝓝 (unitWeight (S.L x y) i)) := by
  simpa only [rpow_one] using ratio_limit f S one_pos r s i

end YMCS.Marked.Stress
end
