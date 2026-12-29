import CloverShellMoments
/-! A single bound including centered, bare and reference-shifted products. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Forest Torus.Vacuum.Comparison
variable {w : Field N → ℝ} {C D t u z B : ℝ} {L : Period} {x : Site N}
variable {ι : Type*} {l : Filter ι} {r : ι → Mesh 1}
variable {F H : Field N → ℂ} {s α A : ℝ} {m : ℕ}
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (half_conj)
variable {P : ℝ}

theorem moment_bound (g : 0 < β) (h : FaceControl N β k P) (v : 0 ≤ B) (hn : 1 ≤ n)
    (p : Fin n → Label) (x : Fin n → Site N) (d : Fin n → ℂ) (b : ∀ i, ‖d i‖ ≤ B) :
    variationOf β k (fun U => ‖shifted β p x d U‖) ≤ momentBound (ratio N β k) B P n := by
  have t := bin_envelope (B:=(2+B)^n) β k (shifted_cont β p x d).norm
    (bins_int β k x) (clover_bins g v hn p x d b)
  exact t.trans (mul_le_mul_of_nonneg_left (bins_bound g h x) (by positivity))

theorem center_bound (g : 0 < β) (h : FaceControl N β k P) (v : 0 ≤ B)
    (j : PairHeat M β k B) (hn : 1 ≤ n)
    (p : Fin n → Label) (x : Fin n → Site N) (y : Fin n → Site M) :
    variationOf β k (fun U => ‖shifted β p x (fun i => target β k (p i) (y i)) U‖) ≤
      momentBound (ratio N β k) (2 * ratio M β k * B) P n := by
  have t := ratio_pos g.le k M
  exact moment_bound g h (by positivity) hn p x _ (fun i => target_heat g.le j _ _)

end YMCS.Marked.Shell
end
