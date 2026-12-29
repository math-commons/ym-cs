import CylinderConvex

/-!
# A bounded endpoint for the weighted first difference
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
variable {ι : Type} [Fintype ι] {s₀ : ι → ℕ} {R q : ℝ}
variable {S : Base} {t₀ t₁ b₀ R₀ : ℝ}
open scoped InnerProductSpace NNReal
open UniformSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : Word S → E}

def weighted (S : Base) (l : ℕ) (P : Plan m) (μ : ℝ) (n j : ℕ) :=
  timeWeight μ j * oscillation (corr l P (S.period (halfLength n))) j j

lemma late_swap (f : Replicas.Profile l Z₀) (p : Forward S.x S.y P) :
    ∀ᶠ n in atTop, oscillation (corr l P (S.period (halfLength n))) n n ≤
      lateCost S Z₀ n * |corr l P (cell (length (3*n)) S.x S.y) 0 0| := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ j, P.pos j 2 < n :=
    eventually_all.mpr fun _ => tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [h,eventually_gt_atTop 0] with n u x
  have c : ((↑(3*n) : ℝ)/3) = n := by push_cast;ring
  have d : ((↑(large n) : ℝ)/3) = halfLength n := by unfold large halfLength;push_cast;ring
  have t : Within S P ((↑(3*n) : ℝ)/3) := by rw [c];exact ⟨by positivity,p,u⟩
  have v := swap_bound f (by omega : 0 < 3*n) (d:=3*n+3) rfl
    (by unfold large;omega : large n = 3*n+3*n+(3*n+3)) t
  rw [c,d] at v
  exact v

theorem Cooling.one_late (a : Cooling Z₀ S.x S.y z d μ C) (f : Replicas.Profile l Z₀)
    (b : 0 < d) (v : 0 < μ) (k : 0 < C) (p : Forward S.x S.y P) :
    ∃ B, ∀ᶠ n in atTop, weighted S l P μ n n ≤ B := by
  obtain ⟨B,y,u⟩ := Cooling.late (S:=S) a b v k
  have t : Tendsto (fun n => 3*n : ℕ → ℕ) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 3*n by omega) tendsto_id
  have e : Tendsto (fun n => corr l P (cell (length (3*n)) S.x S.y) 0 0)
      atTop (𝓝 (gram S l P P).re) := by
    simp only [corr,move_zero]
    exact (Complex.continuous_re.tendsto _).comp
      (((tends l S.px S.py (p.pair p)).comp (length_top.comp t)).const_mul (sign P))
  refine ⟨B*(|(gram S l P P).re|+1),?_⟩
  filter_upwards [late_swap (S:=S) f p,u,e.abs.eventually (gt_mem_nhds
    (lt_add_one _))] with n h w g
  unfold weighted
  refine (mul_le_mul_of_nonneg_left h (show 0 ≤ timeWeight μ n from (exp_pos _).le)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul w g.le (abs_nonneg _) y

theorem weighted_midpoints (l : ℕ) (μ : ℝ) (p : Forward S.x S.y P) :
    ∀ᶠ n in atTop, Midpoints (weighted S l P μ n) n := by
  obtain ⟨b,h⟩ := within_exists (S:=S) p
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop b)]
    with n v
  intro i e
  have u : (i:ℝ)+2 ≤ n := by exact_mod_cast e
  have a (t : ℝ) (x : 0 ≤ t) (y : t ≤ i+2+1) : Within S (move P t) (halfLength n) :=
    h.later x (by unfold halfLength;linarith)
  unfold weighted timeWeight
  push_cast
  exact midpoint_weight l μ (a i (by positivity) (by linarith))
    (a _ (by positivity) (by linarith)) (a _ (by positivity) (by linarith))
    (a _ (by positivity) le_rfl)

#print axioms late_swap
#print axioms Cooling.one_late
#print axioms weighted_midpoints

end YMCS.Marked.InfiniteBox.Cylinder
