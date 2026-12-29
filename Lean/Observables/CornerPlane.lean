import CornerFit

/-!
# Pass the signed estimate to one fixed reference plane before sending the offsets away
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Filter
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Corner.Clover
open Torus Torus.Bridge Torus.Rigid
open Chart Half Reversal
open InfiniteBox InfiniteBox.Discrete
variable {N : Shape} {d e o i j : Axis} {x : Chart.Index} {r s n m l : ℕ}
variable {P : Pattern m} {U V : Input} {f g : Input → ℂ}
variable {w : Mesh 1} {L : Axis → ℕ}

variable {I J : Type} [Fintype I] [Fintype J]
variable {α : Type*} {φ : Filter α} {G : α → Mesh 1} {H : ℝ}
variable {B : Batch I} {X : B.Sites}

variable {Y : α → B.Sites} {D : Period} {a : Plan m} {b : Plan n}
open ThermalBound (Scalar)
open Five.Exterior.Counts (Start)

def scaleCost (d : ℕ) := Real.exp (21*Real.log (d+1:ℝ))

lemma scale_mono {j k : ℕ} (h : j ≤ k) : scaleCost j ≤ scaleCost k :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) (by exact_mod_cast Nat.succ_le_succ h)) (by norm_num))

lemma cube_side (n : ℕ) : periods n n n = fun _ => BoxControl.length n := by
  funext d
  fin_cases d <;> rfl

omit [Fintype I] in
lemma Batch.Follows.eight (h : B.Follows φ G Y) (g : Growing φ G) :
    B.eight.Follows φ G (fun u => B.eightSites (Y u)) :=
  ((h.pair g.1 0).pair g.1 1).pair g.1 2

theorem Batch.Follows.eventually_lt {R : ℝ}
    (h : B.Follows φ G Y) (g : Growing φ G) (p : B.Positive) (s : Scalar l r)
    (e : ‖B.eight.limit l‖ * scaleCost r < R) :
    ∀ᶠ u in φ, ‖B.lattice (Y u) (G u) l‖^8 < R := by
  obtain ⟨d,σ,_,j,_,a⟩ := Five.Exterior.Counts.physical s
  have t := (B.eight.cubes s p.eight).norm.mul_const (scaleCost d)
  have m := (mul_le_mul_of_nonneg_left (scale_mono j) (norm_nonneg _)).trans_lt e
  have C : ∀ᶠ n in atTop, ∀ i, Clear (B.eight.plan i) (periods n n n) :=
    eventually_all.mpr fun i => large_clear (p.eight i)
  obtain ⟨n,o,b,c,v⟩ := ((Cylinder.length_top.eventually (a.and p.inside)).and
    (C.and (t.eventually (gt_mem_nhds m)))).mono
      (fun i z => And.intro z.1.1 (And.intro z.1.2 z.2)) |>.exists
  rw [cube_side] at c v
  have w := (((h.eight g).cube l g.1 o.pos c).norm.mul_const (scaleCost d)).eventually
    (gt_mem_nhds v)
  filter_upwards [h.control g o b,w] with u y z
  exact y.trans_lt z

theorem Batch.Follows.bound [φ.NeBot] {z : ℂ}
    (h : B.Follows φ G Y) (g : Growing φ G) (p : B.Positive) (s : Scalar l r)
    (v : Tendsto (fun u => B.lattice (Y u) (G u) l) φ (𝓝 z)) :
    ‖z‖^8 ≤ ‖B.eight.limit l‖*scaleCost r := by
  by_contra! m
  obtain ⟨R,a,b⟩ := exists_between m
  obtain ⟨_,c,d⟩ := ((h.eventually_lt g p s a).and
    ((v.norm.pow 8).eventually (lt_mem_nhds b))).exists
  exact d.not_ge c.le

#print axioms scale_mono
#print axioms cube_side
#print axioms Batch.Follows.eight
#print axioms Batch.Follows.eventually_lt
#print axioms Batch.Follows.bound

end YMCS.Marked.Corner.Clover
