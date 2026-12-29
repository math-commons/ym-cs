import AnalyticLinks

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate
namespace YMCS.Torus.Vacuum.Germ
open Prediction LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

theorem projection {m : E → Block} (h : ∀ i j, ContDiffAt ℝ ω (fun a => m a i j) x)
    (pos : 1/2 < Prediction.size (m x)) (fallback : E → Block) (i j : Color) :
    ContDiffAt ℝ ω (fun a => Prediction.choose (m a) (fallback a) i j) x := by
  have d : ContDiffAt ℝ ω (fun a => (m a).det.re) x := by
    simp only [det_fin_two]
    exact real (((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0)))
  have p : 0 < Prediction.size (m x) := by linarith
  have hs : ContDiffAt ℝ ω (fun a => Prediction.size (m a)) x :=
    d.sqrt (Real.sqrt_pos.mp p).ne'
  have k := (cx hs).inv (Complex.ofReal_ne_zero.mpr p.ne')
  refine (k.mul (h i j)).congr_of_eventuallyEq ?_
  filter_upwards [hs.continuousAt.tendsto.eventually (lt_mem_nhds pos)] with y hy
  rw [Prediction.choose, if_pos (le_of_lt hy)]
  rfl

theorem at_lift {A : E → Space M} (h : ContDiffAt ℝ ω A x) :
    FieldAt (fun a => lift (A a)) x := by
  intro e i j
  have k := contDiffAt_pi.mp (contDiffAt_pi.mp h e)
  have t : ∀ u v, ContDiffAt ℝ ω (fun a => line (A a e) 1 u v) x := by
    intro u v
    have p := cx (k 0)
    have q := cx (k 1)
    have r := cx (k 2)
    fin_cases u <;> fin_cases v <;> simp [line,algebra] <;> fun_prop
  exact projection t (lt_of_lt_of_le (by norm_num) (size_line _)) (fun _ => (1:SU).val) i j

lemma coord_one : coord (1:Field M) = 0 := by
  funext e i
  simp [coord,color,one_apply]

theorem FieldAt.coordinates {U : E → Field M} (h : FieldAt U x) (z : U x = 1) :
    ContDiffAt ℝ ω (fun a => coord (U a)) x := by
  apply contDiffAt_pi.mpr
  intro e
  apply contDiffAt_pi.mpr
  intro i
  apply ((real (h e 0 0)).inv (by simp [z])).mul
  unfold color
  split_ifs <;> simp only [Complex.ofReal_re]
  · exact imag (h e 0 0)
  · exact real (h e 0 1)
  · exact imag (h e 0 1)

theorem FieldAt.back {U : E → Field M} (h : FieldAt U x) (z : U x = 1) :
    ∀ᶠ a in 𝓝 x, lift (coord (U a)) = U a := by
  simp only [funext_iff,eventually_all]
  intro e
  have p : 0 < ((U x e).val 0 0).re := by simp [z]
  filter_upwards [(real (h e 0 0)).continuousAt.tendsto.eventually (lt_mem_nhds p)] with y hy
  exact recover (U y) e hy

theorem Regular.eval {A : Field M → ℝ} (r : Regular A) {U : E → Field M}
    (h : FieldAt U x) (z : U x = 1) : ContDiffAt ℝ ω (fun a => A (U a)) x := by
  have a : ContDiffAt ℝ ω (A ∘ lift) (coord (U x)) := by rw [z,coord_one]; exact r
  exact (a.comp (g := A ∘ lift) x (h.coordinates z)).congr_of_eventuallyEq
    ((h.back z).mono (fun y hy => congrArg A hy.symm))

theorem regular_wilson (β : ℝ) : Regular (M := M) (fun U => β * energy U) :=
  contDiffAt_const.mul (at_lift (M := M) contDiffAt_id).action

end
end YMCS.Torus.Vacuum.Germ
