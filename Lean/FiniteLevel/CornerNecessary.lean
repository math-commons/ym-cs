import CornerLarge
/-!
# Late success on every common even mesh at any fixed positive aspect
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Corner
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open FiveBox FiveBox.CapSignal
variable {B : Schedule} {l j t x y a b c i s n m r Q d : ℕ}
variable {U : Modes} {F : Logs} {p q u v ε : ℝ}
open Torus.ShortTrace (Padded)
open Ladder
variable {L : ℕ} {C z : ℝ} {w Z : ℕ → ℝ}
variable {P : Period → ℝ} {G : ℕ → Logs}
open Plateau (whole cut)

open LimitRank

lemma below (g : Uniform (Stress.rect P) z (log d)) (i : 0 < d) (k : (d:ℝ) < C)
    (h : 0 < L) (u : 0 < a) (v : 0 < b) (w : 0 < c) :
    ∀ᶠ R in atTop, value (sample (relative P R) R) L (a,b,c) ≤ C := by
  have s := integer_limit g h u v w
  have e : 0 ≤ log d := log_nonneg (by exact_mod_cast i)
  have y : 0 ≤ log d/(L:ℝ)^3 * vol (a,b,c) := by simp only [vol]; positivity
  have q := (exp_le_exp.mpr (sub_le_self (log d) y)).trans_eq (exp_log (by positivity))
  exact (s.eventually_lt_const (q.trans_lt k)).mono fun _ u => u.le

def Both (B : Schedule) (l r L : ℕ) :=
  ∀ᶠ j in atTop, Compare (whole B l j) L (threshold r) ∧ Compare (cut B l j) L (threshold r)

theorem necessary (g : ThermalBound.Scalar l r) (h : 0 < L) :
    ∀ᶠ R in atTop, ∀ B : Schedule, B.R = R → Even B.H → Both B l r L := by
  obtain ⟨P,p,_⟩ := Descent.common_profile (l:ℤ) one_pos
  obtain ⟨z,d,i,k,t⟩ := (AlongTime.Window.standard_iff p).mpr g
  have q : (d:ℝ) < r + 1/16 := by linarith only [show (d:ℝ) ≤ r by exact_mod_cast k]
  have e : (r:ℝ)+1/16 < threshold r := by unfold threshold; linarith
  have m : 0 < threshold r := by unfold threshold; positivity
  filter_upwards [below t i q h one_pos one_pos one_pos,below t i q h one_pos one_pos h,
    below t i q h one_pos h h] with R a b c
  rintro B rfl u
  have v : Three (sample (relative P B.R) B.R) L (r+1/16) := ⟨a,b,c⟩
  filter_upwards [(measure B p h).late h v e,(capped_measure B u p h).late h v e,
    finite_iff (Plateau.whole_positive B l) h m,finite_iff (Plateau.cut_positive B u l) h m]
    with j h₁ h₂ g₁ g₂
  exact ⟨g₁.mpr h₁,g₂.mpr h₂⟩

theorem dyadic (g : ThermalBound.Scalar l r) (h : 0 < L) :
    ∀ᶠ m in atTop, Both (regularGrid m) l r L := by
  have v : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [v.eventually (necessary g h)] with m u
  exact u _ rfl (grid_even m)

#print axioms below
#print axioms necessary
#print axioms dyadic
end YMCS.Marked.FiniteLevel.Corner
