import LoopTimeRightMesh
import LoopTimeReadings
/-!
# Uniformity of capped tests and stability under arbitrary physical date collisions
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Grid
variable {I : Type} {G : Grid I} {f : Filter I} {u v w : Tape ℝ}
variable {p q : I → ℝ → ℤ} {z r : I → ℤ} {t : ℝ}
variable {l : ℕ} {S : Data}

open scoped NNReal InnerProductSpace
open UnitTime

open MomentCap
variable {α : Type} {K : Set α} {m : ℕ}

lemma uniform_congr {A B : I → α → ℂ} {Y : α → ℂ}
    (h : ∀ ε > 0, ∀ᶠ j in f, ∀ x, dist (A j x) (B j x) < ε) :
    TendstoUniformlyOn A Y f K → TendstoUniformlyOn B Y f K := by
  simp only [Metric.tendstoUniformlyOn_iff]
  intro b ε p
  filter_upwards [h (ε/2) (by positivity),b (ε/2) (by positivity)] with j u d x k
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add (d x k) (u x)).trans_eq (add_halves _))

variable (b : Tendsto G.beta f atTop)
  (c : ∀ᶠ j in f, Layer.Control (G.box j) (G.beta j) (l:ℤ) m m)
include b c

theorem uniform_cap_iff (X : α → Tape ℝ) (Y : α → ℂ) (K : Set α) :
    TendstoUniformlyOn (fun j x => G.capReading l m j (X x)) Y f K ↔
    TendstoUniformlyOn (fun j x => G.thermal l (X x) j) Y f K := by
  have u (ε : ℝ) (p : 0 < ε) : ∀ᶠ j in f,
      ∀ x, dist (G.capReading l m j (X x)) (G.thermal l (X x) j) < ε := by
    filter_upwards [c,((charge_small m).comp b).eventually (gt_mem_nhds p)] with j d h x
    rw [dist_eq_norm]
    exact (cap_bound d _).trans_lt h
  exact ⟨uniform_congr u,uniform_congr (fun ε p => (u ε p).mono fun _ h x => by
    rw [dist_comm]
    exact h x)⟩

theorem cap_right_iff [f.NeBot] (a : G.HasLimit f l S) :
    (∀ x, TendstoUniformlyOn (fun j t => G.capReading l m j (rightTape x t))
      (fun t => S (rightTape x t)) f (Set.Icc 0 1)) ↔ NoJump S := by
  rw [← a.uniformRight_iff]
  exact forall_congr' fun x => uniform_cap_iff b c (rightTape x) _ _

def RobustCap (G : Grid I) (f : Filter I) (l m : ℕ) (S : Data) : Prop :=
  ∀ L : Script I, G.Fits f L → Tendsto
    (fun j => regular (G.beta j) l (radiusAt m (G.beta j)) (read (G.loops j) (perform L j)))
    f (𝓝 (S (target L)))

theorem robust_cap_iff [f.NeBot] (a : G.HasLimit f l S) :
    G.RobustCap f l m S ↔ NoJump S := by
  rw [← a.robust_iff]
  refine forall_congr' fun L => forall_congr' fun _ => ?_
  have t : Tendsto (fun j => dist
      (regular (G.beta j) l (radiusAt m (G.beta j)) (read (G.loops j) (perform L j)))
      (moment (G.beta j) l (G.loops j) (perform L j))) f (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (c.mono fun _ d => by rw [dist_eq_norm]; exact d.estimate _) ((charge_small m).comp b)
  exact ⟨fun h => h.congr_dist t,fun h => h.congr_dist
    (t.congr fun _ => dist_comm _ _)⟩

end Grid

#print axioms Grid.uniform_congr
#print axioms Grid.uniform_cap_iff
#print axioms Grid.cap_right_iff
#print axioms Grid.robust_cap_iff

end YMCS.Torus.WilsonLoop.Time
