import SheetDefs
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart ShortTrace
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f h : Period → ℝ} {x y t : ℝ} {m : ℕ}
variable {U V W : Set ℝ}

open Vacuum.Slice.Continuation.Combined.Axial RegularCover
open Vacuum.Slice.Continuation (inputGrid)
open Vacuum.Forest (count)
variable {τ F d γ σ D B V A : ℝ} {n : ℕ} {M : Shape} {r : Recipe l τ k}

def sheetError (d σ V F : ℝ) := 12*exp (-(d/8*F)) + V*F^3*(2*exp (-(σ*F)))

lemma sheet_error (V : ℝ) (v : 0 < d) (w : 0 < σ) :
    Tendsto (sheetError d σ V) atTop (𝓝 0) := by
  have x := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (d/8) (by positivity)
  have y := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 σ w
  simp only [rpow_zero,one_mul,neg_mul] at x y
  have e := (x.const_mul 12).add (y.const_mul (V*2))
  rw [mul_zero,mul_zero,add_zero] at e
  refine e.congr (fun j => ?_)
  rw [sheetError,show (3:ℝ) = ↑(3:ℕ) by norm_num,rpow_natCast]
  ring

lemma sheet_small (v : 0 < d) :
    ∀ᶠ F in atTop, 2*exp (-(d/8*F)) ≤ 1/2 := by
  have x := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (d/8) (by positivity)).const_mul 2
  simp only [rpow_zero,one_mul,neg_mul,mul_zero] at x
  exact x.eventually (ge_mem_nhds (by norm_num))

lemma sheet_algebra {a b u v x y e m : ℝ}
    (i : |(b+v) - 2*(a+u)| ≤ m) (j : |u+x| ≤ 2*(2*e)) (k : |v+y| ≤ 2*(2*e)) :
    |(2*x-y) - (2*a-b)| ≤ 12*e+m := by
  rw [abs_le] at *
  constructor <;> linarith

end
end YMCS.Torus.ObservationGrid
