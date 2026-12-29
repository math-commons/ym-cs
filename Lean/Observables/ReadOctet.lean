import ReadTiny

/-!
# Polynomial control of marked inputs suffices for every large cube
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead
open MeasureTheory
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length priceAt)
open ThermalBound (Scalar)
open Five Five.Exterior
open scoped InnerProductSpace ComplexConjugate ComplexOrder
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}
open YMCS.Five.Exterior.Slab YMCS.Five.Exterior.Slab.Reading
open Five.Exterior.LimitRank
variable {δ : ℝ}
variable {μ z : ℝ}

lemma kills_power (u : 0 < μ) (p : 0 ≤ C) (m d : ℕ) :
    Tendsto (fun n : ℕ => C * (n:ℝ)^m * threshold d μ n) atTop (𝓝 0) := by
  have w := (threshold_limit d (half_pos u)).const_mul C
  rw [mul_zero] at w
  have z := pref_pos d
  refine squeeze_zero' (Eventually.of_forall fun n =>
    mul_nonneg (by positivity) (threshold_pos ..).le) ?_ w
  filter_upwards [polynomial_cost (show 0 < μ/6 by positivity) m] with n v
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v p)
    (threshold_pos ..).le).trans_eq ?_
  simp only [threshold,unitSize]
  rw [mul_assoc,mul_left_comm (exp _) _ _,← exp_add]
  congr 3
  ring

theorem octet_bound (s : Scalar l r) (h : Valid P) (u : 0 < μ) (d : ℕ) :
    ∃ Y : ℕ → ℝ, (∀ᶠ n in atTop, Sized l P n (Y n)) ∧
      Tendsto (fun n => Y n * threshold d μ n) atTop (𝓝 0) := by
  obtain ⟨C,j,p,b⟩ := growth s h
  refine ⟨fun n => (C+1)*(n:ℝ)^j,?_,kills_power u (by positivity) j d⟩
  filter_upwards [h.rooms,b,eventually_ge_atTop 1] with n q z a
  haveI := BoxControl.fine_live
  have x : band n n := ⟨le_rfl,by omega⟩
  have v := z n n n x x x
  have e : ‖octet l P n‖ ≤ C*(n:ℝ)^j :=
    le_of_tendsto (octet_limit l h q).norm (Eventually.mono v fun _ g => g univ)
  have g := one_le_pow₀ (n:=j) (show (1:ℝ) ≤ n by exact_mod_cast a)
  have lg : 1 ≤ (C+1)*(n:ℝ)^j := one_le_mul_of_one_le_of_one_le (by linarith only [p]) g
  exact ⟨q,by positivity,(show ‖octet l P n‖ < (C+1)*(n:ℝ)^j by
    linarith only [e,g]).trans_le (le_self_pow₀ lg (by decide : (8:ℕ) ≠ 0))⟩

#print axioms kills_power
#print axioms octet_bound

end YMCS.Marked.InfiniteBox.FiniteRead
