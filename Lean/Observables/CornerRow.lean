import CornerMatrix

/-!
# An exponent for each occupied row with no transverse shape restriction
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



variable {D : Gate (model p j h) I} {A : WilsonSlice.Mat I} {q : Interior N r → ℂ}
open YMCS.StripPrice YMCS.StripPrice.Cut
open Real
open Torus.Vacuum Torus.Vacuum.Comparison

variable [DecidableEq I] {Y : WilsonSlice.Mat I} {x z : ℝ}

theorem holder (v : Y.PosSemidef) (w : trace (Y^s) = (z:ℂ)) (y : 0 < z)
    (a : x = ‖(A*Y^(s-(r+1))).trace‖) (u : 0 < i) (e : Chart.span r i ≤ s) :
    (x/z)^(2*i) ≤ ‖trace ((Aᴴ*A)^i)‖ / exp ((Chart.span r i : ℝ)/s * log z) := by
  have o : 0 ≤ x := a.symm ▸ norm_nonneg _
  rcases o.eq_or_lt with k|b
  · rw [← k,zero_div,zero_pow (by omega : 2*i ≠ 0)]
    positivity
  have k : A ≠ 0 := by rintro rfl; simp [a] at b
  have t := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (log_bound v w y a b u e)
    (side_pos u).le)
  have q : exp (side i * log (x/z)) = (x/z)^(2*i) := by
    rw [show side i = ((2*i:ℕ):ℝ) by simp [side],exp_nat_mul,exp_log (div_pos b y)]
  rw [q,mul_sub,mul_div_cancel₀ _ (side_pos u).ne',← mul_div_assoc,
    mul_comm (side i) (log z),mul_div_assoc,Shell.Unpaired.side_div,
    exp_sub,exp_log (sewn_pos k i),mul_comm (log z)] at t
  exact t.trans (div_le_div_of_nonneg_right (Complex.re_le_norm _) (exp_pos _).le)

omit [DecidableEq I] in
theorem encode (D : Gate (model p j h) I) (z : Continuous f) (r : ℕ) :
    ∃ A, Encodes D (sides N) (f ∘ tape (r:=r) N) A := by
  have v := z.comp (tape_cont (r:=r) N)
  obtain ⟨B,H⟩ := isCompact_univ.exists_bound_of_continuousOn v.continuousOn
  have i : 0 < max B 1 := one_pos.trans_le (le_max_right _ _)
  obtain ⟨g,c,t⟩ := separate i v.measurable (fun x => (H x (Set.mem_univ _)).trans (le_max_left _ _))
  exact ⟨_,_,inferInstance,g,c,t,rfl⟩

#print axioms holder
#print axioms encode

end YMCS.Marked.Corner
