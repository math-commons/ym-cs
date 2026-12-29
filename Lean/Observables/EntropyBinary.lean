import EntropyPhysical

/-!
# A two-state lower bound from a normalized heat list
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical
namespace YMCS.Marked.Stress.Time
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
open Torus.Bridge.Chart Real
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {t x y z u v a b : ℝ} {n m j r : ℕ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}
variable {A C : ι → ℝ} {N M J K : ι → ℕ} {Q : ι → Mesh 1}
variable {F G X : ℕ → ℝ} {B D Y : ι → ℕ → ℝ}
variable {I : Type} [Fintype I] {W : ℕ → ℂ} {c : I → ℝ} {s : I → ℕ}

open Five.Exterior.OneSquare Five.Exterior.OneSquare.Gibbs.Adjacent
open Five.Exterior.Slab.AlongTime.Pressure (size)
variable {R H : ℝ} {k₀ : ℕ} {o : Mesh 1}

open MeasureTheory

open Five.Exterior.LimitRank
variable {δ ε μ D K₀ A₀ : ℝ}
variable {W₁ : Period → ℝ}
open InfiniteBox.Cylinder (Unsplit UniformSeparation crossSection grow_two Flat)
variable {sp : Five.Exterior.Spectrum (rect P)}

def binary (x : ℝ) := -x * log x - (1-x)*log (1-x)

def share (f : ℝ → ℝ) (X : ℕ → ℝ) (t : ℝ) (i : ℕ) := X i ^ t / exp (f t)

lemma scale_list (h : HeatList f X) (p : 0 < t) :
    HeatList (fun s => f (t*s) - f t*s) (share f X t) := by
  refine ⟨fun i => div_nonneg (rpow_nonneg (h.1 _) _) (exp_pos _).le,
    fun i j e => div_le_div_of_nonneg_right
      (rpow_le_rpow (h.1 _) (h.2.1 e) p.le) (exp_pos _).le,?_⟩
  intro s v
  rw [exp_sub,exp_mul (f t)]
  refine ((h.2.2 (t*s) (mul_pos p v)).div_const _).congr_fun fun i => ?_
  rw [share,Real.div_rpow (rpow_nonneg (h.1 i) _) (exp_pos _).le,rpow_mul (h.1 i)]

lemma tail_power {Y : ℕ → ℝ} (h : HeatList g Y) (e : g 1 = 0) (u : 1 ≤ x) :
    exp (g x) ≤ Y 0 ^ x + (1-Y 0) ^ x := by
  have a := h.sides 1 one_pos
  have b := h.sides 1 (one_pos.trans_le u)
  simp only [sum_range_one,e,exp_zero,rpow_one] at a b
  have r : rest Y 1 1 = 1 - Y 0 := by linarith
  have z := h.rest_lower 1 one_pos
  rw [rpow_one,r] at z
  have s := h.rest_upper 1 u
  rw [r] at s
  rw [← b]
  apply add_le_add le_rfl
  refine s.trans ?_
  have c := (h.1 _).trans z
  conv_rhs => rw [break_power c u,rpow_one]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow (h.1 _) z (sub_nonneg.mpr u)) c

theorem binary_floor (h : HeatList f X) (p : 0 < t) (a : share f X t 0 < 1) :
    binary (share f X t 0) ≤ entropy f t := by
  let y := share f X t 0
  have b : 0 < y := div_pos (rpow_pos_of_pos h.top _) (exp_pos _)
  have c : 0 < 1-y := sub_pos.mpr a
  have d : HasDerivAt f (deriv f t) (t*1) := by
    rw [mul_one]
    exact ((heat_smooth h).diff _ p).hasDerivAt
  have j := hasDerivAt_id' (1:ℝ)
  have r := ((d.comp 1 (j.const_mul t)).sub (j.const_mul (f t))).exp
  change HasDerivAt (fun s => exp (f (t*s) - f t*s))
    (exp (f (t*1) - f t*1) * (deriv f t * (t*1) - f t*1)) 1 at r
  have s := (HasDerivAt.const_rpow b j).add (HasDerivAt.const_rpow c j)
  have l := (hasDerivAt_iff_tendsto_slope_left_right.mp r).2
  have u := (hasDerivAt_iff_tendsto_slope_left_right.mp s).2
  have v : _ ≤ _ := le_of_tendsto_of_tendsto l u (by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have z : 1 < x := hx
    rw [slope_def_field,slope_def_field]
    apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr z.le)
    simp only [Pi.add_apply,mul_one,sub_self,exp_zero,rpow_one]
    have q := tail_power (scale_list h p) (by simp) z.le
    change exp (f (t*x) - f t*x) ≤ y ^ x + (1-y)^x at q
    linarith only [q])
  simp only [mul_one,sub_self,exp_zero,one_mul,rpow_one] at v
  change binary y ≤ entropy f t
  unfold binary entropy
  linarith only [v]

#print axioms scale_list
#print axioms tail_power
#print axioms binary_floor

end YMCS.Marked.Stress.Time
