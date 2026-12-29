import TimeSandwich

/-!
# An absolute difference majorant yields all physical derivative limits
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

lemma linear (A : ι → ℝ) (B D : ι → ℕ → ℝ) (x z : ℝ) (r : ℕ) (i : ι) (m : ℕ) :
    diffs A (fun i n => x * B i n + z * D i n) r i m =
      x * diffs A B r i m + z * diffs A D r i m := by
  induction r generalizing m with
  | zero => rfl
  | succ r ih =>
    simp only [diffs,delta,down,ih]
    ring

lemma All.neg (h : All A l B f) (p : Fine A l) :
    All A l (fun i m => -B i m) (fun t => -f t) := by
  intro r
  exact (((constant (l:=l) (tendsto_const_nhds (x:=(-1:ℝ))) A r).mul (h r) p)).replace
    (by simp) (by simp)

theorem dominated [l.NeBot] (a : Fine A l) (w : movingLimit A l B f)
    (v : movingLimit A l D g) (d : Smooth f)
    (e : ∀ r, ∀ᶠ i in l, ∀ m, 2 ≤ m → |diffs A D r i m| ≤ x * diffs A B r i m) :
    All A l D g := by
  have b (y : ℝ) : movingLimit A l (fun i n => x*B i n + y*D i n)
      (fun t => x*f t+y*g t) :=
    fun t p N z => ((w t p N z).const_mul x).add ((v t p N z).const_mul y)
  have h (y : ℝ) (u : y = 1 ∨ y = -1) :
      ConvexSteps A l (fun i n => x*B i n + y*D i n) := by
    intro r
    filter_upwards [e r] with i k m j
    rw [linear]
    rcases u with rfl|rfl <;> linarith only [abs_le.mp (k m j)]
  have s (y : ℝ) : Smooth (fun t => (x*f t + y*g t) + (x*f t + -y*g t)) := by
    intro t p
    simp_rw [show ∀ t, (x*f t + y*g t) + (x*f t + -y*g t) = (2*x)*f t from fun _ => by ring]
    exact contDiffAt_const.mul (d t p)
  have plus := pair_jets a (b 1) (b (-1)) (h 1 (.inl rfl)) (h (-1) (.inr rfl)) (s 1)
  have neg := pair_jets a (b (-1)) (b 1) (h (-1) (.inr rfl)) (h 1 (.inl rfl))
    (by simpa only [neg_neg] using s (-1))
  intro r
  have k := constant (l:=l) (tendsto_const_nhds (x:=(1/2:ℝ))) A r
  exact (k.mul ((plus r).add (neg.neg a r)) a).replace (by intros;ring) (by intros;ring)

#print axioms linear
#print axioms All.neg
#print axioms dominated

end YMCS.Marked.Stress.Time
