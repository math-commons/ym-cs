import RectanglePowers
/-!
# The two-state power sum in terms of the ratio of the two probabilities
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
def light (v : ℝ) := v/(1+v)

def powerPair (a v : ℝ) := pair a (light v)

def Valid (v : ℝ) := 0 ≤ v ∧ v < 1

lemma Valid.light_small (m : Valid v) : Small (light v) := by
  have d := m.1
  unfold light
  refine ⟨by positivity,(div_lt_iff₀ (by positivity : 0 < 1+v)).mpr ?_⟩
  linarith [m.2]

lemma Valid.power (m : Valid v) (e : 0 < a) : Valid (v^a) :=
  ⟨rpow_nonneg m.1 _,by simpa using rpow_lt_rpow m.1 m.2 e⟩

lemma light_mono (j : 0 ≤ u) (e : u ≤ v) : light u ≤ light v := by
  have y := j.trans e
  unfold light
  field_simp
  linarith

lemma power_antitone (m : Valid v) (h : 0 ≤ u) (e : u ≤ v) (a : 1 < x) :
    powerPair x v ≤ powerPair x u :=
  pair_mono (Valid.light_small ⟨h,e.trans_lt m.2⟩) a (light_mono h e) m.light_small.2.le

lemma norm_pair (m : Valid v) (a : ℝ) :
    powerPair a v = (1+v^a)/(1+v)^a := by
  have e := m.1
  rw [powerPair,pair,light,show 1-v/(1+v) = 1/(1+v) by field_simp;ring,
    Real.div_rpow e (by positivity),Real.div_rpow zero_le_one (by positivity),one_rpow,← add_div,add_comm]

lemma power_pos (m : Valid v) (a : ℝ) : 0 < powerPair a v := by
  have e := m.1
  rw [norm_pair m]
  positivity

lemma lighten (m : Valid v) (u : Small p) (h : p ≤ light v) :
    ∃ w, Valid w ∧ w ≤ v ∧ light w = p := by
  have e := m.1
  have z := u.rest
  refine ⟨p/(1-p),⟨div_nonneg u.1 z.le,(div_lt_one z).mpr u.lt⟩,?_,?_⟩
  · rw [light,le_div_iff₀ (by positivity)] at h
    rw [div_le_iff₀ z]
    linarith only [h]
  rw [light,show 1+p/(1-p) = 1/(1-p) by field_simp;ring,div_div_div_cancel_right₀ z.ne',div_one]

theorem pair_law (m : Valid v) (a b : ℝ) :
    powerPair b (v^a) = powerPair (a*b) v / (powerPair a v)^b := by
  have e := m.1
  have l := rpow_nonneg e a
  have q : ∀ w : ℝ, 0 ≤ w → powerPair b w = (1+w^b)/(1+w)^b := by
    intro w u
    rw [powerPair,pair,light,show 1-w/(1+w) = 1/(1+w) by field_simp;ring,
      Real.div_rpow u (by positivity),Real.div_rpow zero_le_one (by positivity),one_rpow,← add_div,add_comm]
  rw [q _ l,norm_pair m,norm_pair m,rpow_mul e,rpow_mul (by positivity : 0 ≤ 1+v),
    Real.div_rpow (by positivity) (by positivity),div_div_div_cancel_right₀ (by positivity)]

#print axioms Valid.light_small
#print axioms Valid.power
#print axioms light_mono
#print axioms power_antitone
#print axioms norm_pair
#print axioms power_pos
#print axioms lighten
#print axioms pair_law
end YMCS.Marked.FiniteLevel.Rectangle
