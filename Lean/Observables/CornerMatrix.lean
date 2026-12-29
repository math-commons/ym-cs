import CornerRaw

/-!
# Single-row Hölder inequality with an arbitrary empty remainder
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Corner
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart
open LengthChange (rect count Port)
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → WilsonSlice.Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

variable {u v w c i : ℕ} {d e : Axis} {f g : Input → ℂ}
open Sewing (Encodes)



variable {D : Gate (model p j h) I} {B₁ : WilsonSlice.Mat I} {q : Interior N r → ℂ}
open YMCS.StripPrice YMCS.StripPrice.Cut
open Real
open Torus.Vacuum Torus.Vacuum.Comparison

variable [DecidableEq I] {Y : WilsonSlice.Mat I} {x z : ℝ}

lemma compress (B₁ : WilsonSlice.Mat I) (u : 0 < i) :
    ‖trace ((B₁ᴴ*B₁)^i)‖ ≤ ‖trace ((B₁ᴴ*B₁)^1)‖^i := by
  let G := modes B₁
  have m : 0 ≤ ∑ j, G.e j ^ i := sum_nonneg fun j _ => pow_nonneg (G.nn j) _
  have q : 0 ≤ ∑ j, G.e j := sum_nonneg fun j _ => G.nn j
  rw [G.trace,G.trace,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg m]
  simp only [pow_one,abs_of_nonneg q]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero u.ne'
  rw [pow_succ',Finset.sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (G.nn j)
    (single_le_sum (fun j _ => G.nn j) (mem_univ j)) _) (G.nn j)

lemma log_bound (v : Y.PosSemidef) (w : trace (Y^s) = (z:ℂ)) (y : 0 < z)
    (a : x = ‖(B₁*Y ^ (s-(r+1))).trace‖) (b : 0 < x)
    (u : 0 < i) (e : Chart.span r i ≤ s) :
    Real.log (x/z) ≤ Real.log (sewn B₁ i) / side i - Real.log z / units r s := by
  have g := (Shell.span_large r u).trans e
  have h := units_mono e r
  rw [units_span] at h
  have j := (side_pos u).trans_le h
  have k : B₁ ≠ 0 := by rintro rfl; simp [a] at b
  have t := Chart.gap g
  have L : units r s * ((r+1:ℕ):ℝ) = s := by
    rw [units,div_mul_cancel₀ _ (by positivity)]
  obtain ⟨D⟩ := cut_trace (Cut.frame v) (modes B₁) (by omega : 0 < s-(r+1)) t
    (show Real.exp (Real.log x) ≤ _ by rw [exp_log b,a])
  have c := D.normalized ((side_min u).trans h)
    ((Cut.frame v).norm (by omega) L (show trace (Y^s) = ((Real.exp (units r s * (Real.log z / units r s))):ℂ)
      by rw [mul_div_cancel₀ _ j.ne',exp_log y,w]))
    ((sewn_norm (sewn_pos k i) u (show side i = 2*i from rfl)).unit.raise (side_pos u) h)
  rwa [mul_div_cancel₀ _ j.ne',← log_div b.ne' y.ne'] at c

#print axioms compress
#print axioms log_bound

end YMCS.Marked.Corner
