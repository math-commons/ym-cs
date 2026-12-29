import RectangleWeights
/-!
# Comparison at a later time with a possibly different power
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Rectangle
open Torus Torus.ShortTrace Torus.ObservationGrid
open Five Five.Exterior Five.Exterior.LimitRank Five.Exterior.Slab InfiniteBox
open Stress.Time (share scale_list tail_power)
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
variable {l d : ℕ} {S : ℝ}
variable {a b c h p q r u v w : ℝ}
def moment (f : ℝ → ℝ) (t a : ℝ) := exp (f (t*a) - f t*a)

lemma moment_law (f : ℝ → ℝ) (t s b : ℝ) :
    moment f (t*s) b = moment f t (s*b) / (moment f t s)^b := by
  unfold moment
  rw [← exp_mul,← exp_sub,mul_assoc]
  congr 1
  ring

lemma dilate (w : HeatList f X) (p : 0 < t) (m : Valid v) (e : 1 < a) (j : a ≤ b)
    (l : powerPair a v ≤ moment f t a) : powerPair b v ≤ moment f t b :=
  higher (scale_list w p) (by simp) e j m.light_small l

theorem cool (h : HeatList f X) (p : 0 < t) (m : Valid v) (e : 1 < s) (r : s ≤ a)
    (j : 1 < b) (k : a ≤ s*b) (l : powerPair a v ≤ moment f t a) :
    powerPair b (v^s) ≤ moment f (t*s) b := by
  obtain ⟨q,u,d,g⟩ := matched (scale_list h p) (by simp) (e.trans_le r) m.light_small l
  obtain ⟨w,wv,c,rfl⟩ := lighten m u d
  have y := one_pos.trans e
  have z := h
  apply (power_antitone (m.power y) (wv.power y).1 (rpow_le_rpow wv.1 c y.le) j).trans
  rw [pair_law wv,moment_law]
  have lo : moment f t s ≤ powerPair s w :=
    lower (scale_list z p) (by simp) e r u g
  exact div_le_div₀ (exp_pos _).le (dilate z p wv (e.trans_le r) k g.le)
    (Real.rpow_pos_of_pos (exp_pos _) _) (rpow_le_rpow (exp_pos _).le lo (one_pos.trans j).le)

#print axioms moment_law
#print axioms dilate
#print axioms cool
end YMCS.Marked.FiniteLevel.Rectangle
