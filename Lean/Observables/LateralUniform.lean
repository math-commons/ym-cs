import LateralMass

/-!
# All bounded aspects have a common heat limit with exponentially small deficit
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

def Flat (β : ℝ) (k : ℤ) (Z : ℝ) :=
  ∀ K : ℕ, 1 ≤ K → ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop,
    ∀ a ∈ Set.Icc t (K*t), ∀ b ∈ Set.Icc t (K*t), ∀ c ∈ Set.Icc t (K*t),
      |exp (Lattice.error β k a b c) - Z| < ε

lemma scale_top (p : 1 ≤ K) : Tendsto (fun t : ℕ => K*t) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ p) tendsto_id

lemma toll_anti (p : 0 < r) (q : 0 < M) : Antitone (toll r M) := by
  intro a b l
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr l) (stretch_pos p q).le)))
    (mul_nonneg (by norm_num) (log_nonneg (by simp)))

theorem Ready.flat (h : Ready β k r n M) (w : Settles β k r M A) :
    Flat β k (exp A) := by
  intro K v ε e
  have g := (toll_zero h.rank h.rate).const_mul (2*(K:ℝ))
  rw [mul_zero] at g
  have i := ((w.2.1.comp (scale_top v)).sub g).rexp
  have j := (w.2.1.add g).rexp
  rw [sub_zero] at i
  rw [add_zero] at j
  filter_upwards [h.squeeze K,i.eventually (lt_mem_nhds (show exp A-ε < exp A by linarith)),
    j.eventually (gt_mem_nhds (show exp A < exp A+ε by linarith))] with t y a b
  intro _ x _ z _ d
  obtain ⟨u,k⟩ := y _ x _ z _ d
  exact abs_lt.mpr ⟨by linarith only [lt_of_lt_of_le a (exp_le_exp.mpr u)],
    by linarith only [lt_of_le_of_lt (exp_le_exp.mpr k) b]⟩

theorem Ready.deficit (h : Ready β k r n M) (w : Settles β k r M A) (v : 1 ≤ K) :
    ∀ᶠ t in atTop, ∀ a ∈ Set.Icc t (K*t), ∀ b ∈ Set.Icc t (K*t), ∀ c ∈ Set.Icc t (K*t),
      exp A - exp (Lattice.error β k a b c) ≤ exp A * ((2*K+1)*toll r M t) := by
  filter_upwards [h.squeeze K,(scale_top v).eventually w.2.2] with t y z
  intro a e b f c g
  have i := (y a e b f c g).1
  have j := toll_anti h.rank h.rate (Nat.le_mul_of_pos_left t v)
  have p : A-((2*K+1)*toll r M t) ≤ Lattice.error β k a b c := by linarith only [i,j,z]
  have u := exp_le_exp.mpr p
  rw [sub_eq_add_neg,exp_add] at u
  linarith only [u,mul_le_mul_of_nonneg_left (add_one_le_exp (-((2*K+1)*toll r M t))) (exp_pos A).le]

#print axioms scale_top
#print axioms toll_anti
#print axioms Ready.flat
#print axioms Ready.deficit

end YMCS.Five.Exterior.Counts
