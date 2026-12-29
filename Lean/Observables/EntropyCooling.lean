import EntropyShare

/-!
# Cooling the mass outside the largest thermal weight at an explicit rate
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

lemma share_cooling (h : HeatList f X) (p : 0 < t) (d : 1 ≤ v) :
    heatMass f X (t*v) ≤ 1 + ((1-share f X t 0)/share f X t 0)^v := by
  let y := share f X t 0
  have b : 0 < y := div_pos (rpow_pos_of_pos h.top _) (exp_pos _)
  have u : y ≤ 1 := by
    have s := h.2.2 t p
    dsimp only [y,share]
    rw [div_le_one (exp_pos _),← s.tsum_eq]
    exact s.summable.le_tsum 0 (fun i _ => rpow_nonneg (h.1 _) _)
  have q := tail_power (scale_list h p) (by simp) d
  change exp (f (t*v) - f t*v) ≤ y^v + (1-y)^v at q
  have a := div_le_div_of_nonneg_right q (rpow_pos_of_pos b v).le
  rw [add_div,div_self (rpow_pos_of_pos b v).ne',
    ← Real.div_rpow (sub_nonneg.mpr u) b.le] at a
  have j : exp (f (t*v) - f t*v) / y^v = heatMass f X (t*v) := by
    dsimp only [y,share]
    rw [exp_sub,exp_mul (f t),Real.div_rpow (rpow_nonneg (h.1 _) _) (exp_pos _).le,
      heatMass,rpow_mul (h.1 _),div_div_div_cancel_right₀ (rpow_pos_of_pos (exp_pos _) _).ne']
  rwa [j] at a

def Cooling (x v : ℝ) :=
  1/2 < x ∧ x < 1 ∧ 1 ≤ v ∧ 9 * (1 + ((1-x)/x)^v)^2 ≤ 10

lemma cooled_mass (h : HeatList f X) (g : ConvexOn ℝ (Set.Ioi 0) f) (p : 0 < t)
    (d : Cooling x v) (e : entropy f t ≤ binary x) :
    9 * heatMass f X (t*v) ^ 2 ≤ 10 := by
  obtain ⟨a,b,u,w⟩ := d
  have r := top_share h g p a b e
  have z : 0 < x := by linarith
  have c := z.trans_le r
  have j : share f X t 0 ≤ 1 := by
    rw [share,div_le_one (exp_pos _)]
    have s := h.2.2 t p
    rw [← s.tsum_eq]
    exact s.summable.le_tsum 0 (fun i _ => rpow_nonneg (h.1 _) _)
  have k := div_nonneg (sub_nonneg.mpr j) c.le
  have l : (1-share f X t 0)/share f X t 0 ≤ (1-x)/x := by
    rw [div_le_div_iff₀ c z]
    linarith only [r]
  have m := (share_cooling h p u).trans (add_le_add le_rfl
    (rpow_le_rpow k l (zero_le_one.trans u)))
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mass_pos h (mul_pos p (one_pos.trans_le u))).le m 2) (by norm_num : (0:ℝ)≤9)).trans w

#print axioms share_cooling
#print axioms cooled_mass

end YMCS.Marked.Stress.Time
