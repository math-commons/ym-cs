import LateralTail

/-!
# Exponential total deficit of the retained weights plus mass of the discarded weights
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Counts
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked
open Slab.AlongTime
open Slab.AlongTime.Lattice (density_bounds)
open Stress (TwoStep leafLog bareList bare_valid unitWeight normalize_sum)
variable {β ε α A B C L R η μ z M : ℝ} {k : ℤ} {l d : ℕ}
variable {n j m t s x y a b c i r h K : ℕ}
variable {X D Y : ℕ → ℝ} {P : Period → ℝ} {q : Mesh 1}
variable {G : ℕ → ℕ → ℝ}

variable {v w : ℕ}

open Pressure (latticePressure fixed_lattice perSite perSite_laws two_pos_nat)

variable {J N : ℕ}

def loss (β : ℝ) (k : ℤ) (d t x y : ℕ) :=
  (d:ℝ) - retained β k d t x y + discarded β k d t x y

def StableBand (β : ℝ) (k : ℤ) (d : ℕ) (μ : ℝ) :=
  ∀ K : ℕ, 1 ≤ K → ∃ B : ℝ, 0 < B ∧ ∀ᶠ t in atTop,
    ∀ a ∈ Set.Icc (2*t) (K*t), ∀ b ∈ Set.Icc t (K*t), ∀ c ∈ Set.Icc t (K*t),
      loss β k d a b c ≤ B * exp (-μ*t)

lemma error_control (p : 0 ≤ β) (a : 2 ≤ t) (k : ℤ) (d x y : ℕ) :
    |exp (Lattice.error β k t x y) - d| ≤ loss β k d t x y := by
  have n : 0 ≤ discarded β k d t x y :=
    tsum_nonneg fun i => (valid (bare_valid k x y p) a).nn _
  have q := (retained_range p a k d x y).2
  rw [← split_heat p a k d x y,loss,abs_le]
  constructor <;> linarith

theorem Ready.band (h : Ready β k r n M) (w : Settles β k r M A) (v : exp A = d)
    (z : Ready β k d N η) :
    StableBand β k d (min (stretch r M) η) := by
  intro K g
  let D : ℝ := d * (2*K+1)*(15*log (r+1:ℝ))
  have o : 0 ≤ log (r+1:ℝ) := log_nonneg (by simp)
  have d₀ : 0 ≤ D := by unfold D;positivity
  refine ⟨D+2*(d+1),by positivity,?_⟩
  filter_upwards [h.deficit w g,z.reach_late K,eventually_ge_atTop N] with t f y p
  obtain ⟨J,i,_,q⟩ := y
  intro a u b s c j
  have e : exp (Lattice.error β k t b c) ≤ d+1 := (exp_le_exp.mpr
    (i.mass b ⟨s.1,s.2.trans q⟩ c ⟨j.1,j.2.trans q⟩)).trans_eq (exp_log (by positivity))
  let μ := min (stretch r M) η
  have m : discarded β k d a b c ≤ (d+1)*exp (-μ*t) := by
    rw [mul_comm]
    exact (z.cool_tail p u.1 (p.trans s.1) (p.trans j.1)).trans
      (mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (neg_le_neg (min_le_right _ _)) (by positivity))) e (exp_pos _).le (exp_pos _).le)
  have x : (d:ℝ) - exp (Lattice.error β k a b c) ≤ D*exp (-μ*t) := by
    have z := f a ⟨(by omega : t ≤ 2*t).trans u.1,u.2⟩ b s c j
    rw [v,toll,← mul_assoc,← mul_assoc,← neg_mul] at z
    exact z.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (by positivity))) d₀)
  change _ ≤ (D+2*(d+1))*exp (-μ*t)
  rw [← split_heat h.nn ((z.floor.trans p).trans
    ((by omega : t ≤ 2*t).trans u.1)) k d b c] at x
  unfold loss
  linarith only [m,x]

#print axioms error_control
#print axioms Ready.band

end YMCS.Five.Exterior.Counts
