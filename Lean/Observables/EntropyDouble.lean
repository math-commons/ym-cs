import EntropyPurity

/-!
# Cooling a doubled-time measurement to ninety percent purity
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

lemma double_cooled (h : HeatList f X) (p : 0 < t) (d : PairCap v H)
    (e : effective f t ≤ H) : effective f (t*v) ≤ 10/9 := by
  obtain ⟨u,x,⟨a,b,i,w⟩,y⟩ := d
  have r := top_from_two h p a b u y e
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
  have m := (share_cooling h p i).trans (add_le_add le_rfl
    (rpow_le_rpow k l (zero_le_one.trans i)))
  have q := mul_pos p (one_pos.trans_le i)
  have o := pow_le_pow_left₀ (mass_pos h q).le m 2
  have g := mul_pos two_pos q
  rw [effective_eq h,div_le_iff₀ (mass_pos h g)]
  linarith only [mass_ge h g,w,o]

open Five.Exterior.Slab
variable {S : ℝ}

lemma double_rate (i : 0 < S) (p : 0 < R) (d : PairCap v H)
    (e : ∃ᶠ o in Thin.meshes S R (1/v), Thin.raw 1 k₀ o ≤ H) :
    ∃ α, (1/10)/R < α ∧ Certified k₀ α := by
  obtain ⟨P,a,_⟩ := Descent.common_profile (k₀:ℤ) one_pos
  have u := d.admissible.pos
  have t := one_div_pos.mpr u
  have j := le_of_tendsto_of_frequently (Thin.raw_limit a one_pos i p t) e
  obtain ⟨X,g⟩ := (unpriced one_pos a p).lists two_pos two_pos
  have m := double_cooled g t d j
  rw [one_div_mul_cancel u.ne',effective,mul_one] at m
  refine ⟨_,Fourth.tenth p,Fourth.at_1_10.certify a p ?_⟩
  unfold purity
  rw [show Five.box P R 2 2 2 - 2*Five.box P R 1 2 2 =
    -(2*Five.box P R 1 2 2 - Five.box P R 2 2 2) by ring,exp_neg,← one_div,
    le_div_iff₀ (exp_pos _)]
  linarith only [m]

#print axioms double_cooled
#print axioms double_rate

end YMCS.Marked.Stress.Time
