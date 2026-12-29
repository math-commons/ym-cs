import OrbitRatio
import TwinOscillation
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

def Recipe.byPeriod (r : Recipe l τ k) (t x y F : ℝ) (n : ℕ) :=
  let M := atStop t x y F
  periodicRatio r.setup r.γ r.D F n M (twiceTime M)

def Recipe.periodTest (r : Recipe l τ k) (R : ℝ) :=
  ∀ t x y, ShortTriple R t x y → Quiets l (r.byPeriod t x y)

lemma common_radius (v : 0 < V) (w : 0 < D) :
    ∃ R, 0 < R ∧ 54*R^3 ≤ D ∧ 54*R^3 ≤ V*fraction R := by
  let R := min 1 (min (V/54) (D/54))
  have p : 0 < R := by unfold R; positivity
  have q : R ≤ 1 := min_le_left _ _
  have i : R ≤ V/54 := (min_le_right _ _).trans (min_le_left _ _)
  have j : R ≤ D/54 := (min_le_right _ _).trans (min_le_right _ _)
  have k : R^2 ≤ R := pow_le_of_le_one p.le q (by decide)
  have m : R^3 ≤ R := pow_le_of_le_one p.le q (by decide)
  refine ⟨R,p,by linarith,?_⟩
  rw [fraction,min_eq_right q]
  linarith only [mul_le_mul_of_nonneg_right k p.le,mul_le_mul_of_nonneg_right i p.le]

lemma period_error (q : 0 < b) (v : 0 < σ) (W : ℝ) :
    Tendsto (fun F => 12*exp (-(4*(b*F))) + W*F^3*exp (-(σ*F))) atTop (𝓝 0) := by
  have x := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (4*b)
    (by positivity)).const_mul 12
  have y := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 σ v).const_mul W
  simp only [rpow_zero,one_mul,neg_mul,mul_zero] at x y
  have z := x.add y
  rw [add_zero] at z
  refine z.congr fun j => ?_
  rw [show (3:ℝ) = ↑(3:ℕ) by norm_num,rpow_natCast]
  simp only [mul_assoc]

end
end YMCS.Torus.ObservationGrid
