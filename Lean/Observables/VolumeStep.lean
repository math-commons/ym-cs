import VolumeTicket

/-!
# A quantitative change of a single physical side using a uniform cap
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
open BoxControl (priceAt price_limit small cheap)
variable {Z₀ : Period → ℝ} {z : ℝ}
variable {A B D : Beam} {u v M : ℝ}
open Five.Exterior.LimitRank (pref Fast)


variable {E : ℝ} {α : Type} {φ : Filter α} {D₃ : α → Period}
open Variation (factor deviation)

open Corner.Clover (recordAt Growing Batch)
variable {G₁ : α → Mesh 1} {Z₁ : α → Fin m → Axis → ℤ}

open Torus.ObservationGrid (cell)
variable {V₁ W₁ : ℝ}

def Capped (l : ℕ) (P : Plan m) (H R : ℝ) :=
  ∀ A B D : Beam, R ≤ A.size → R ≤ B.size → R ≤ D.size → Holds l P A B D H

lemma Capped.cycle (h : Capped l P H M) : Capped l (spin P) H M := by
  intro A B D a b c
  exact (h D A B c a b).cycle

def edgeCost (H : ℝ) (d : ℕ) (μ L V : ℝ) := √(H*(32*deviation d μ L V))

lemma Ticket.step (k : Ticket Z₀ z d n μ) (j : 0 < d) (f : Replicas.Profile l Z₀)
    (o : Room P n) (cap : Capped l P H M) (p : 0 ≤ H) (e : M ≤ length n)
    (a : length n ≤ A.size) (b : length n ≤ B.size) (g : 0 < u)
    (q : factor (length n) (length n + u + u) A.size B.size ≤ V₁)
    (v : deviation d μ (length n) V₁ ≤ 1/2) :
    ∀ᶠ w in BoxControl.fine,
      dist (read l P A B (longer o.1 g) w) (read l P A B (arm o.1) w) ≤
        edgeCost H d μ (length n) V₁ := by
  have h := cap A B (arm o.1) (e.trans a) (e.trans b) e
  have t := BoxControl.positive o.1
  have s := t.trans_le a
  have w := t.trans_le b
  have y : 0 < V₁ := lt_of_lt_of_le (by unfold Variation.factor; positivity) q
  have h₀ : 0 < deviation d μ (length n) V₁ := by
    have := LimitRank.pref_pos d
    unfold Variation.deviation
    positivity
  have m := (k.price j o.1 a b g q v).trans_lt (show
    16*deviation d μ (length n) V₁ < 32*deviation d μ (length n) V₁ by linarith)
  filter_upwards [o.safe,h,(limit_price f A B o.1 g).abs.eventually (gt_mem_nhds m)] with i r c b₁
  exact Real.le_sqrt_of_sq_le ((stretch o.1 g r c).trans (mul_le_mul_of_nonneg_left b₁.le p))

lemma Capped.read_bound (cap : Capped l P H M) (h : Inside P (rect_size D A B))
    (a : M ≤ A.size) (b : M ≤ B.size) (c : M ≤ D.size) :
    ‖physical l P (rect_size D A B)‖ ≤ H := by
  haveI := BoxControl.fine_live
  exact le_of_tendsto (read_limit l h).norm ((cap A B D a b c).mono fun _ w => w {base})

#print axioms Capped.cycle
#print axioms Ticket.step
#print axioms Capped.read_bound

end YMCS.Marked.InfiniteBox
