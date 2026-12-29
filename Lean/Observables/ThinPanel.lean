import ThinTop
import TrialWindowIntegrated

/-!
# A single Rayleigh lower bound on one signed transfer power
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare.Thin
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}


open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N V u B : ℝ} {w : ℕ → ℝ}
variable {m : ℕ}

open Strip.Cutoff Slab.Integrated Slab.AlongTime.Window
open scoped InnerProductSpace ComplexConjugate
variable {α prices : ℕ → ℝ} {H : Strip.Cutoff.Panel}
variable {T₀ : Tower α prices g₂ k R 2 2}

def Share (H : Strip.Cutoff.Panel) (m : ℕ) (C : ℝ) :=
  ∃ v : Slab.V H, ‖v‖ = 1 ∧ 0 < (⟪v,tick H m v⟫_ℂ).re ∧
    (H.T^m).trace.re ≤ C*(⟪v,tick H m v⟫_ℂ).re

def good (W : ℕ → ℝ) (t C : ℝ) :=
  Strip.Cutoff.traceAt W t ≤ C * W 0 ^ t

lemma share_iff (p : 0 ≤ C) (j : 0 < m) (v : 0 < maximum H m) :
    Share H m C ↔ (H.T^m).trace.re ≤ C * maximum H m := by
  constructor
  · rintro ⟨f,a,_,b⟩
    have y := tick_rayleigh H m f
    rw [a,one_pow,mul_one] at y
    exact b.trans (mul_le_mul_of_nonneg_left y p)
  intro h
  obtain ⟨f,a,b⟩ := eigen_trial v j
  exact ⟨f,a,b.trans_gt v,by rwa [b]⟩

lemma price_free (H : Strip.Cutoff.Panel) (c C : ℝ) (q : 0 < δ) (j : 0 < m) :
    good (weights H c δ) (δ*m) C ↔ (H.T^m).trace.re ≤ C * maximum H m := by
  change (∑' i, Strip.Cutoff.power (weights H c δ) (δ*m) i) ≤
    C * Strip.Cutoff.power (weights H c δ) (δ*m) 0 ↔ _
  rw [(power_sum q H c j).tsum_eq,power_tick q,mul_left_comm C,
    mul_le_mul_iff_right₀ (exp_pos _)]
  rfl

lemma positive_top (H : Strip.Cutoff.Panel) (c : ℝ) (q : 0 < δ) (m : ℕ)
    (v : 0 < weights H c δ 0) : 0 < maximum H m := by
  have b : 0 < Strip.Cutoff.power (weights H c δ) (δ*m) 0 := rpow_pos_of_pos v _
  rw [power_tick q] at b
  exact pos_of_mul_pos_right b (exp_pos _).le

def Trial (T : Tower α prices g₂ k R 2 2) (t C : ℝ) (i : ℕ) :=
  Share (T.panel i) (ticksAt α R t i) C

theorem trial_iff (f : Profile α prices g₂ k P) (j : ∀ i, 0 < α i)
    (v : Tendsto α atTop (𝓝[>] 0)) (a : 0 < R) (h : HeatList (fun t => box P R t 2 2) X)
    (p : 0 ≤ C) (t : ℝ) (T : Tower α prices g₂ k R 2 2) :
    ∀ᶠ i in atTop, Trial T t C i ↔ good (T.list i) (Strip.Cutoff.reading α R t i) C := by
  have b := tendsto_pi_nhds.mp ((T.data f j v a two_pos two_pos).ordered h) 0
  filter_upwards [b.eventually (lt_mem_nhds h.top)] with i u
  have y := div_pos (j i) a
  have e := positive_ticks α R t i
  rw [Trial,Tower.list,Strip.Cutoff.reading,price_free _ _ _ y e]
  exact share_iff p e (positive_top _ _ y _ u)

#print axioms share_iff
#print axioms price_free
#print axioms positive_top
#print axioms trial_iff

end YMCS.Five.Exterior.OneSquare.Thin
