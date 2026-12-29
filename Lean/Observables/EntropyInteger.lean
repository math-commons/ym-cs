import EntropyBand

/-!
# A fixed threshold separates the two possible ground-band behaviors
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

def tolerance (n : ℕ) := 1/(2*(n:ℝ))

lemma tolerance_pos (p : 0 < n) : 0 < tolerance n := by
  unfold tolerance
  positivity

lemma missing (p : 0 < j) (s : j < n) : 2*tolerance n ≤ log n - log j := by
  have q : 0 < (n:ℝ) := by exact_mod_cast p.trans s
  have u : 0 < (j:ℝ) := by exact_mod_cast p
  have v : (j:ℝ) + 1 ≤ n := by exact_mod_cast s
  have w := log_le_sub_one_of_pos (div_pos u q)
  rw [log_div u.ne' q.ne'] at w
  have i : (j:ℝ)/n ≤ 1 - 2*tolerance n := by
    unfold tolerance
    field_simp
    linarith
  linarith

lemma detects (b : Edge X j) (e : |z - (log n - log j)| < tolerance n) :
    z < tolerance n ↔ Flat X n := by
  have h := abs_lt.mp e
  constructor
  · intro p
    have u : n ≤ j := le_of_not_gt fun g => by linarith [missing b.1 g]
    exact fun i g => b.2.2 i (g.trans_le u)
  intro p
  have y : n ≤ j := le_of_not_gt fun g => b.2.1.ne (p j g)
  by_cases q : n = 0
  · subst n
    have t : (1:ℝ) ≤ j := by exact_mod_cast b.1
    rw [Nat.cast_zero,log_zero] at h
    linarith [log_nonneg t]
  have v := log_le_log (show 0 < (n:ℝ) by exact_mod_cast Nat.pos_of_ne_zero q)
    (show (n:ℝ) ≤ j by exact_mod_cast y)
  linarith

#print axioms tolerance_pos
#print axioms missing
#print axioms detects

end YMCS.Marked.Stress.Time
