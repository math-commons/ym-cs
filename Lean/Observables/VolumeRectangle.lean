import VolumeTriple

/-!
# Comparing every larger torus with a cube with no upper bound on volume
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

variable {X Y Z : ℝ}

def relativeVolume (L : Period) (b : ℝ) := factor b (L 2) (L 0) (L 1)

lemma Capped.uniform (cap : Capped l P H M) (h : Inside P L)
    (b : ∀ i, length n < L i) (q : 0 < n) (e : M ≤ length n) :
    ‖physical l P L‖ ≤ H := by
  let u (i) := L i - length n
  let R (i) := longer q (show 0 < u i from sub_pos.mpr (b i))
  have m (i) : (R i).size = L i := by change length n + (L i - length n) = _;ring
  have y (i) : M ≤ (R i).size := by rw [m];exact e.trans (b i).le
  have g : rect_size (R 2) (R 0) (R 1) = L := by
    funext i
    fin_cases i
    · exact m 0
    · exact m 1
    exact m 2
  rw [← g] at h ⊢
  exact cap.read_bound h (y 0) (y 1) (y 2)

lemma Room.larger (o : Room P n) (h : Valid P) (b : ∀ i, length n < L i) : Inside P L := by
  refine ⟨fun i => (BoxControl.positive o.1).trans (b i),h.1,fun j i => ⟨h.2 j i,?_⟩⟩
  have u := b i
  unfold BoxControl.length at u
  linarith [(o.2 j i).2]

theorem Ticket.rectangle (k : Ticket Z₀ z d n μ) (j : 0 < d) (f : Replicas.Profile l Z₀)
    (o : Room P n) (h : Valid P) (cap : Capped l P H M) (p : 0 ≤ H) (e : M ≤ length n)
    (b : ∀ i, length n < L i) (q : 2*relativeVolume L (length n) ≤ V₁) :
    dist (physical l P L) (view l P n n n) ≤ 3*edgeCost (H+H^2) d μ (length n) V₁ := by
  haveI := BoxControl.fine_live
  have u := o.larger h b
  by_cases y : deviation d μ (length n) V₁ ≤ 1/2
  · let v (i) := L i - length n
    have a (i) : 0 < v i := sub_pos.mpr (b i)
    let R (i) := longer o.1 (a i)
    have m (i) : length n + v i = L i := by unfold v;ring
    have g : rect_size (R 2) (R 0) (R 1) = L := by
      funext i
      fin_cases i
      · exact m 0
      · exact m 1
      exact m 2
    have c : Capped l P (H+H^2) M := by
      intro A B D i j r
      exact (cap A B D i j r).mono fun _ w T => (w T).trans (le_add_of_nonneg_right (sq_nonneg _))
    have t := k.triple j f o c (by positivity) e (a 0) (a 1) (a 2) (V₁:=V₁)
      (by rw [m,m,m];exact q) y
    rw [← g] at u ⊢
    exact le_of_tendsto ((read_limit l u).dist
      (view_limit l (inside h o o o) o.1 o.1 o.1)) t
  have a := cap.uniform u b o.1 e
  have r : ‖view l P n n n‖ ≤ H :=
    cap.read_bound (A:=arm o.1) (B:=arm o.1) (D:=arm o.1) (inside h o o o) e e e
  have t : H ≤ edgeCost (H+H^2) d μ (length n) V₁ :=
    Real.le_sqrt_of_sq_le ((le_add_of_nonneg_left p).trans
      (le_mul_of_one_le_right (by positivity) (by linarith)))
  exact (dist_le_norm_add_norm _ _).trans ((add_le_add a r).trans (by linarith))

#print axioms Capped.uniform
#print axioms Room.larger
#print axioms Ticket.rectangle

end YMCS.Marked.InfiniteBox
