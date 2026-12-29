import CylTestHeat

/-!
# A computable error on every cylinder reading from the effective rank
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

def Room (S : Base) (P : Plan m) (n : ℕ) :=
  0 < n ∧ Forward S.x S.y P ∧ Fits P (3*n) ∧
  Clear P (S.period n) ∧ Clear (pair P P) (S.period n)

lemma Forward.room (u : Forward S.x S.y P) : ∀ᶠ n : ℕ in atTop, Room S P n := by
  filter_upwards [eventually_gt_atTop 0,grow_three.eventually u.fits,
    grow_two.eventually (u.1.clear S.px S.py),
    grow_two.eventually ((u.pair u).clear S.px S.py)] with n p g x y
  exact ⟨p,u,g,x,y⟩

def chargeAt (d : ℕ) (θ C : ℝ) := √(|C| * (θ/d))

theorem reading_bound (f : Replicas.Profile l Z₀)
    (h : HeatList (fun t => Stress.rect Z₀ t S.x S.y) W) (a : Stress.Edge W d)
    (r : Room S P n) (b : heatMass (fun t => Stress.rect Z₀ t S.x S.y) W (2*n) ≤ d+θ) :
    dist (torus l S.x S.y P (2*n)) (limit l S.x S.y P) ≤
      chargeAt d θ (connected l S.x S.y P (2*n)) := by
  obtain ⟨p,u,g,i,j⟩ := r
  have v : 0 < 2*(n:ℝ) := by positivity
  have t := tends l S.px S.py u.1
  rw [dist_comm]
  apply le_of_tendsto (t.dist tendsto_const_nhds)
  filter_upwards [u.1.clear S.px S.py,eventually_ge_atTop (2*(n:ℝ))] with T k e
  have n₀ := short_centered f g p S.px S.py e j i k
  have w := price_ratio h S.px S.py v e
  have z := price_nn h v (add_pos_of_pos_of_nonneg (v.trans_le e)
    (sub_nonneg.mpr e) : 0 < T+(T-2*n))
  have q : 0 < (d:ℝ) := by exact_mod_cast a.1
  apply Real.le_sqrt_of_sq_le
  refine n₀.trans (mul_le_mul (le_abs_self _) (w.trans ?_) z (abs_nonneg _))
  have o := div_le_div_of_nonneg_left (Stress.mass_pos h v).le q (a.mass_lower h (v.trans_le e))
  refine (sub_le_sub (o.trans (div_le_div_of_nonneg_right b q.le)) le_rfl).trans_eq ?_
  rw [add_div,div_self q.ne']
  ring

#print axioms Forward.room
#print axioms reading_bound

end YMCS.Marked.InfiniteBox.Cylinder
