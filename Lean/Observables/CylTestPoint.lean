import LateOrder

/-!
# The two-level threshold for a prescribed thermal ground block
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
open LimitRank (Fast pref Uniform)
variable {sp : Spectrum (Stress.rect Z₀)} {κ η δ ε γ M ρ σ : ℝ} {i : ℕ}
variable {ι : Type*} {J : Filter ι} {B₀ : ι → Base} {times : ι → ℝ} {N₀ : ι → ℕ}
open scoped NNReal InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ψ : StateWord → E} {F : CommonTime.Flow E}
open CommonTime (Gap excited)
variable {S : Base} {R θ τ α : ℝ}
open Stress (effective heatMass)

def threshold (d : ℕ) (θ : ℝ) := ((d:ℝ)+θ)^2 / (d+θ^2)

lemma threshold_formula (p : 0 < d) (θ : ℝ) :
    threshold d θ = d+1 - (d:ℝ)*(1-θ)^2/(d+θ^2) := by
  unfold threshold
  have u : 0 < (d:ℝ)+θ^2 := by positivity
  field_simp
  ring

lemma threshold_lt (p : 0 < d) (e : θ < 1) : threshold d θ < d+1 := by
  rw [threshold_formula p]
  exact sub_lt_self _ (div_pos (mul_pos (by positivity) (pow_pos (by linarith) _)) (by positivity))

lemma threshold_gt (p : 0 < d) (q : 0 < θ) (e : θ < 1) : (d:ℝ) < threshold d θ := by
  rw [threshold,lt_div_iff₀ (by positivity)]
  nlinarith only [mul_lt_mul_of_pos_left e (by positivity : 0 < (d:ℝ)*θ),
    show 0 < (d:ℝ)*θ by positivity,sq_nonneg θ]

lemma threshold_mono (p : 0 < d) (q : 0 ≤ θ) (b : θ ≤ τ) (v : τ ≤ 1) :
    threshold d θ ≤ threshold d τ := by
  rw [threshold_formula p,threshold_formula p]
  refine sub_le_sub le_rfl ?_
  have a : (d:ℝ)*(1-τ)^2 ≤ (d:ℝ)*(1-θ)^2 := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith) (by linarith : 1-τ ≤ 1-θ) 2) (by positivity)
  exact (div_le_div_of_nonneg_right a (by positivity : 0 ≤ (d:ℝ)+τ^2)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (add_le_add le_rfl (pow_le_pow_left₀ q b 2)))

theorem tail_comparison (h : HeatList f W) (m : Stress.Edge W d) (v : 0 < T) :
    threshold d (rest (Stress.unitWeight W) d T) ≤ effective f T := by
  rw [Stress.effective_eq h,m.split h v,m.split h (by positivity : 0 < 2*T),threshold]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by
    have := m.1
    exact add_pos_of_pos_of_nonneg (by positivity) (rest_nn (Stress.relative_list h) _ _))
      (add_le_add le_rfl (rest_square (Stress.relative_list h) v d))

#print axioms threshold_formula
#print axioms threshold_lt
#print axioms threshold_gt
#print axioms threshold_mono
#print axioms tail_comparison

end YMCS.Marked.InfiniteBox.Cylinder
