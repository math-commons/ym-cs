import EntropyAspect

/-!
# Extracting the largest share from two times without differencing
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

def PairCap (v H : ℝ) := 1 < H ∧ ∃ x, Cooling x v ∧ H * (x^2+(1-x)^2) ≤ 1

lemma PairCap.admissible (d : PairCap v H) : Admissible v H := by
  obtain ⟨b,x,j,m⟩ := d
  exact ⟨b,x,j,entropy_pair (by linarith [j.1]) j.2.1 (one_pos.trans b) m⟩

lemma top_from_two (h : HeatList f X) (p : 0 < t) (a : 1/2 < x) (b : x < 1)
    (u : 1 < H) (y : H * (x^2+(1-x)^2) ≤ 1) (w : effective f t ≤ H) :
    x ≤ share f X t 0 := by
  have j : H < 2 := (log_lt_log_iff (one_pos.trans u) (by norm_num)).mp
    ((entropy_pair (by linarith) b (one_pos.trans u) y).trans_lt (binary_small a b))
  have v := (effective_ge h p).trans_lt (w.trans_lt j)
  have q : (1/2:ℝ) < share f X t 0 := by
    rw [share,div_lt_div_iff₀ (by norm_num) (exp_pos _),one_mul]
    rw [heatMass,div_lt_iff₀ (rpow_pos_of_pos h.top _)] at v
    linarith only [v]
  have s := tail_power (scale_list h p) (by simp) (by norm_num : (1:ℝ) ≤ 2)
  rw [mul_comm t,mul_comm (f t),Real.rpow_two,Real.rpow_two,
    show f (2*t) - 2*f t = -(2*f t - f (2*t)) by ring,exp_neg] at s
  have l : 1 ≤ H * (share f X t 0 ^ 2 + (1-share f X t 0)^2) := by
    have k := mul_le_mul w s (inv_nonneg.mpr (exp_pos _).le) (one_pos.trans u).le
    rw [effective,mul_inv_cancel₀ (exp_pos _).ne'] at k
    exact k
  have r := le_of_mul_le_mul_left (y.trans l) (one_pos.trans u)
  by_contra! e
  nlinarith only [r,mul_pos (sub_pos.mpr e) (show 0 < x+share f X t 0-1 by linarith)]

theorem direct_aspect (p : 1 < H) (q : H < 2) (r : timeRatio H ≤ v) :
    PairCap v H := by
  have h := one_pos.trans p
  have z := div_pos (sub_pos.mpr q) h
  have m := Real.sqrt_pos.mpr z
  have b := Real.sq_sqrt z.le
  have a : 1/2 < splitShare H := by unfold splitShare;linarith
  have e : splitShare H < 1 := by
    have j : (2-H)/H < 1 := (div_lt_one h).mpr (by linarith)
    unfold splitShare
    nlinarith
  have w := log_pos ((one_lt_div (sub_pos.mpr e)).mpr (show 1-splitShare H < splitShare H by linarith))
  obtain ⟨u,f⟩ := max_le_iff.mp r
  refine ⟨p,_,cooling_log a e u ((div_le_iff₀ w).mp f),?_⟩
  have i := (eq_div_iff h.ne').mp b
  unfold splitShare
  linarith only [i]

#print axioms PairCap.admissible
#print axioms top_from_two
#print axioms direct_aspect

end YMCS.Marked.Stress.Time
