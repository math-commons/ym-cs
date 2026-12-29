import MarkedEnd

/-!
# No loss of thermal exponent in the convergence of marked traces
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}

variable {ι : Type} [Fintype ι]
open scoped InnerProductSpace ENNReal
open Stress (unitWeight heatMass unit_bounds heat_mass_sum)
variable {R Q : ℝ} {g : ℝ → ℂ}

variable {c₀ : ℂ}

lemma weighted_error (h : HeatList f W) (e : Stress.Edge W d) (v : Stress.Beyond W μ)
    (q : 1 < 2*T-R) {a : ℂ} (b : ‖a‖^2 ≤ |K| * (heatMass f W (2*T-R) - d)) :
    ‖a‖ ≤ √(|K| * Stress.effective f 1 * exp (μ*(R+1))) * exp (-μ*T) := by
  have p : 0 < Stress.effective f 1 := exp_pos _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),sq (exp _),← exp_add,
    mul_assoc (|K| * _),← exp_add,show μ*(R+1)+(-μ*T+ -μ*T) = -μ*(2*T-R-1) by ring]
  refine b.trans ?_
  rw [mul_assoc,mul_comm (Stress.effective _ _)]
  exact mul_le_mul_of_nonneg_left (by linarith only [e.tail_bound h v q]) (abs_nonneg _)

lemma unweight (h : HeatList f W) (e : Stress.Edge W d) (v : Stress.Beyond W μ)
    (u : 1 < T) {a : ℂ} :
    dist a c₀ ≤ ‖(heatMass f W T : ℂ)*a - (d:ℂ)*c₀‖ +
      exp μ * Stress.effective f 1 * ‖c₀‖ * exp (-μ*T) := by
  have b := zero_lt_one.trans u
  have w : heatMass f W T - d ≤ exp μ * Stress.effective f 1 * exp (-μ*T) := by
    rw [mul_right_comm,← exp_add,show μ+ -μ*T = -μ*(T-1) by ring]
    linarith only [e.tail_bound h v u]
  rw [dist_eq_norm]
  calc
    _ ≤ ‖(heatMass f W T : ℂ) * (a-c₀)‖ := by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Stress.mass_pos h b).le]
      exact le_mul_of_one_le_left (norm_nonneg _) (Stress.mass_ge h b)
    _ = ‖((heatMass f W T : ℂ)*a - (d:ℂ)*c₀) - ((heatMass f W T - d : ℝ) : ℂ)*c₀‖ := by
      push_cast
      congr 1
      ring
    _ ≤ _ := by
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr (e.mass_lower h b)),
        mul_right_comm _ ‖c₀‖]
      exact mul_le_mul_of_nonneg_right w (norm_nonneg _)

#print axioms weighted_error
#print axioms unweight

end YMCS.Marked.InfiniteBox.Cylinder
