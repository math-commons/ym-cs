import SignedFiveDistribute
/-! Place bounded local masks at arbitrary sites on the torus. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}

variable {n i : ℕ} {v u B C δ : ℝ} {f : Probe}
variable {x : Fin n → Site N} {s : Fin n → Probe} {t : Fin n → ℝ}

def scatter (x : Fin n → Site N) (F : Fin n → Field N → ℂ) (U : Field N) :=
  ∏ j, F j (slide (x j-pivot N) U)

lemma scatter_meas {F : Fin n → Field N → ℂ} (b : ∀ j, Measurable (F j)) :
    Measurable (scatter x F) :=
  Finset.measurable_prod _ fun j _ => (b j).comp (slide_law _).measurable

lemma scatter_small {F : Fin n → Field N → ℂ} (b : ∀ j U, ‖F j U‖ ≤ 1) (U : Field N) :
    ‖scatter x F U‖ ≤ 1 := by
  rw [scatter,norm_prod]
  exact prod_le_one (fun _ _ => norm_nonneg _) (fun j _ => b j _)

def spoke (x : Fin n → Site N) (s : Fin n → Probe) :=
  scatter x (fun j => Unpaired.sample N (s j))

lemma spoke_meas (x : Fin n → Site N) (s : Fin n → Probe) : Measurable (spoke x s) :=
  scatter_meas (fun j => Complex.continuous_ofReal.measurable.comp (query N (s j)).meas)

lemma spoke_small (x : Fin n → Site N) (s : Fin n → Probe) (U : Field N) :
    ‖spoke x s U‖ ≤ 1 := by
  refine scatter_small (fun j V => ?_) U
  rw [Unpaired.sample,Complex.norm_real,Real.norm_of_nonneg ((s j).pos _)]
  exact (s j).hi _

lemma spoke_shift (β : ℝ) (k : ℤ) (x : Fin n → Site N) (s : Fin n → Probe) (v : Site N) :
    expectation β k (spoke (fun j => x j+v) s) = expectation β k (spoke x s) := by
  have g (j : Fin n) (U : Field N) :
      slide (x j-pivot N) (slide v U) = slide (x j+v-pivot N) U := by
    funext z
    have m : addr v (addr (x j-pivot N) z.1) = addr (x j+v-pivot N) z.1 := by
      change z.1 + (x j-pivot N) + v = z.1 + (x j+v-pivot N)
      abel
    simp only [slide,m]
  rw [translated β k (spoke_meas x s) v]
  simp only [spoke,scatter,g]
  rfl

end YMCS.Marked.Shell.LocalPhase
end
