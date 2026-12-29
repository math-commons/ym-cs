import JointMoments

/-!
# A bounded thermal count with one vanishing drop has a second vanishing drop
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.Band
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
variable {l : ℕ} {S : ℝ}
variable {d : ℕ}
variable {W : ℕ → ℝ} {B C D e b : ℝ}
variable {b₀ : ℕ → ℝ}
open Strip.Cutoff Integrated
variable {β w : ℕ → ℝ}
variable {u : ℝ}
variable {H J τ : ℝ} {A M U V : ℕ → ℝ}

def boundIndex (d : ℕ) (H : ℝ) := ⌈exp (H/(d:ℝ)+log d)⌉₊
def plateau (d : ℕ) (H x : ℝ) :=
  (3+factor (boundIndex d H)) * (exp (x/d)-1) * d

lemma plateau_zero (d : ℕ) (H : ℝ) (h : Tendsto X atTop (𝓝 0)) :
    Tendsto (fun n => plateau d H (X n)) atTop (𝓝 0) := by
  have j := ((((h.div_const (d:ℝ)).rexp.sub_const 1).const_mul
    (3+factor (boundIndex d H))).mul_const (d:ℝ))
  simpa [plateau] using j

lemma drop_eq (p : 0 < d) (F : Box) (t x y : ℝ) :
    (cost F d t x y - cost F d (2*t) x y) / d =
      drift (fun s => F s x y) t := by
  rw [div_eq_iff (by positivity : (d:ℝ) ≠ 0)]
  unfold cost drift
  ring

theorem plateau_drop (a : Trace F) (p : 0 < d) (h : 0 < t) (i : 0 < x) (j : 0 < y)
    (b : cost F d t x y ≤ H) :
    cost F d (2*t) x y - cost F d (2*(2*t)) x y ≤
      plateau d H (cost F d t x y - cost F d (2*t) x y) := by
  obtain ⟨X,w⟩ := a.lists i j
  let f := fun s => F s x y
  have q : 0 < (d:ℝ) := by positivity
  have v : Stress.effective f t ≤ boundIndex d H := by
    refine le_trans ?_ (Nat.le_ceil _)
    rw [Stress.effective,exp_le_exp,← sub_le_iff_le_add,le_div_iff₀ q]
    exact b
  have g : 0 ≤ drift f t := by
    rw [show f = fun s => F s x y from rfl,← drop_eq p]
    exact div_nonneg (sub_nonneg.mpr (count_anti a h i j (by linarith) d)) q.le
  rw [plateau,drop_eq p,← div_le_iff₀ q,drop_eq p]
  exact row_change w h _ v g

#print axioms plateau_zero
#print axioms drop_eq
#print axioms plateau_drop

end YMCS.Five.Exterior.Slab.Band
