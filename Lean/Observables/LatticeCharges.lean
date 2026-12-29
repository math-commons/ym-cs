import LatticeMass

/-!
# A single bound controls both padding cost and change in a finite expectation
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Five.Exterior.Slab.AlongTime.Lattice
open YMCS.Marked InfiniteBox Padding
open Torus Torus.ShortTrace Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect count side mass)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Stress (leafLog bareList bare_valid unitWeight)
variable {β ε α K H L R C η μ S : ℝ} {l : ℕ}
variable {n j m t s a b c u d r i : ℕ}
variable {T : Finset Vertex} {w : Mesh 1} {p : Fin m → Label}
variable {A : Fin m → Site (rect a b r r)} {D : Fin m → Site (rect a b r s)}
variable {ι : Type*} {φ : Filter ι} {G : ι → Mesh 1} {N M J : ι → ℕ}

def width (r : ℕ) := LengthChange.side r r

def fits (r : ℕ) (K : ℝ) (a : ℕ) := width r ≤ a ∧ (a:ℝ) ≤ K*width r

structure Charge (β : ℝ) (l r : ℕ) (K ε : ℝ) : Prop where
  live : 0 ≤ β
  small : ε ≤ 1/4
  bounds : ∀ a b n, fits r K a → fits r K b → width r ≤ n → error β l n a b ∈ Set.Icc 0 ε

lemma Charge.toll (h : Charge β l r K ε) (x : fits r K a) (y : fits r K b) :
    Padding.factor β l a b r r (r+1+r) ≤ 2 := by
  rw [factor_eq h.live]
  have i := (h.bounds a b (width r) x y le_rfl).2
  have j := error_nn h.live (show 2 ≤ width (r+1+r) by unfold width LengthChange.side;omega)
    l a b
  have u : 2*error β l (width r) a b - error β l (width (r+1+r)) a b ≤ 1/2 :=
    by linarith [h.small]
  exact (exp_le_exp.mpr u).trans ((exp_estimate (by norm_num : (0:ℝ) ≤ 1/2) le_rfl).trans
    (by norm_num))

lemma Charge.change (h : Charge β l r K ε) (x : fits r K a) (y : fits r K b) (u : r ≤ s) :
    |LengthChange.price β l a b r s| ≤ 4*ε := by
  rw [price_eq h.live]
  have w := h.bounds a b (width r) x y le_rfl
  exact price_abs _ _ _ h.small w (h.bounds _ _ _ x y (by unfold width LengthChange.side;omega))
    (h.bounds _ _ _ x y (by unfold width LengthChange.side;omega))

def height (r i : ℕ) := 2^i*(r+1)-1

lemma width_height (r i : ℕ) : width (height r i) = 2^i*width r := by
  have : 0 < (2:ℕ)^i*(r+1) := by positivity
  unfold width LengthChange.side height
  rw [show r+1+r+1 = (r+1)+(r+1) by omega,mul_add (2^i) (r+1) (r+1)]
  omega

lemma height_step (r i : ℕ) : height r (i+1) = height r i + 1 + height r i := by
  have : 0 < (2:ℕ)^i*(r+1) := by positivity
  unfold height
  rw [pow_succ',mul_assoc]
  omega

theorem Ready.charges (h : Ready β l (width r)) (g : 0 ≤ K) (s : budget K i ≤ 1/4) :
    Charge β l (height r i) K (budget K i) := by
  refine ⟨h.1,s,fun a b n x y v => ?_⟩
  rw [fits,width_height] at x y
  rw [width_height] at v
  exact h.cover g x.1 y.1 v x.2 y.2

#print axioms Charge.toll
#print axioms Charge.change
#print axioms width_height
#print axioms height_step
#print axioms Ready.charges

end YMCS.Five.Exterior.Slab.AlongTime.Lattice
