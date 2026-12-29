import SlabSwapRate

/-!
# A single bounded weighted second difference per large cube
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open Five.Exterior.LimitRank (pref Fast)
variable {F₀ : Period → ℝ} {z : ℝ}

def halfLength (n : ℕ) := 3*(n:ℝ)+1

def shortPeriods (n : ℕ) := periods (large n) (large n) (3*n)

def weightedJump (l : ℕ) (P : Plan m) (μ : ℝ) (n j : ℕ) :=
  timeWeight μ j * oscillation (corr l P (sides (halfLength n))) j j

lemma short_boxes : Comparable atTop shortPeriods := by
  refine ⟨fun n => 2*(n:ℝ),4,by norm_num,tendsto_natCast_atTop_atTop.const_mul_atTop two_pos,?_⟩
  filter_upwards [eventually_ge_atTop 1] with n h
  have t : (1:ℝ) ≤ n := by exact_mod_cast h
  intro i
  fin_cases i <;> simp [shortPeriods,periods,large,BoxControl.length] <;>
    constructor <;> linarith

lemma short_clear (p : Function.Injective P.pos) :
    ∀ᶠ n in atTop, Clear P (shortPeriods n) := by
  have y : Tendsto (fun n => 3*n : ℕ → ℕ) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 3*n by omega) tendsto_id
  have z : Tendsto large atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ large n by unfold large;omega) tendsto_id
  filter_upwards [y.eventually (moved p).rooms,z.eventually (moved p).rooms] with n q h
  exact (shift_clear ..).mp (inside (moved p) h h q).clear

lemma late_swap (f : Replicas.Profile l F₀) (p : Upper P) :
    ∀ᶠ n in atTop, oscillation (corr l P (sides (halfLength n))) n n ≤
      lateCost F₀ n * |corr l P (shortPeriods n) 0 0| := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ j i, |P.pos j i| < n :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [h,short_clear (pair_inj p p),eventually_gt_atTop 0] with n u g x
  have c : ((↑(3*n) : ℝ)/3) = n := by push_cast;ring
  have d : ((↑(large n) : ℝ)/3) = halfLength n := by unfold large halfLength;push_cast;ring
  have t : Fits P ((↑(3*n) : ℝ)/3) := by rw [c];exact ⟨by positivity,p,u⟩
  have v := swap_bound f (by omega : 0 < 3*n) (d:=3*n+3) rfl
    (by unfold large;omega : large n = 3*n+3*n+(3*n+3)) t g
  rw [c,d] at v
  exact v

theorem one_late (s : Scalar l r) (f : Replicas.Profile l F₀)
    (a : Fast (Stress.rect F₀) z d (pref d) μ) (b : 0 < d) (v : 0 < μ) (p : Upper P) :
    ∃ B, ∀ᶠ n in atTop, weightedJump l P μ n n ≤ B := by
  obtain ⟨B,y,u⟩ := late_uniform a b v
  have e : Tendsto (fun n => corr l P (shortPeriods n) 0 0) atTop (𝓝 (gram l P P).re) := by
    simp only [corr,move_zero]
    exact (Complex.continuous_re.tendsto _).comp
      ((limit s (pair_inj p p) short_boxes).const_mul (sign P))
  refine ⟨B*(|(gram l P P).re|+1),?_⟩
  filter_upwards [late_swap f p,u,e.abs.eventually (gt_mem_nhds
    (lt_add_one _))] with n h k g
  unfold weightedJump
  refine (mul_le_mul_of_nonneg_left h (show 0 ≤ timeWeight μ n from (exp_pos _).le)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul k g.le (abs_nonneg _) y

#print axioms short_boxes
#print axioms short_clear
#print axioms late_swap
#print axioms one_late

end YMCS.Marked.InfiniteBox
