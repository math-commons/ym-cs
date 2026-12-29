import LatticeCharges

/-!
# One-sided word transport for both even and odd destination counts
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Discrete
open Padding
open Five.Exterior.Slab.AlongTime.Lattice (Ready Charge width height height_step width_height fits allowance allowance_pos budget budget_decay)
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

lemma front_match {x : Site (rect a b r r)} {y : Site (rect a b r s)} {v : Vertex}
    (h : LengthChange.Match x y) (q : v 2 = false) :
    LengthChange.Match (Board.site x v) (Board.site y v) := by
  obtain ⟨m,p,z⟩ := h
  simp [LengthChange.Match,Board.site,m,p,q,z]
  exact ⟨rfl,rfl⟩

lemma same_front (h : ∀ j, LengthChange.Match (A j) (D j)) (g : ∀ j, margin r 2 (A j))
    (f : Front T) (w : Mesh 1) (l : ℕ) (p : Fin m → Label) :
    LengthChange.avg (LengthChange.count a b r s) (beta 1 w.a) l (piece w l p A T) =
      avg w l p D T := by
  rw [LengthChange.avg,avg]
  refine congrArg (expectation (beta 1 w.a) (l:ℤ)) (funext fun U =>
    prod_congr rfl fun v e => prod_congr rfl fun j _ => ?_)
  exact congrArg (fun y => (y - center (beta 1 w.a) l w.ref (p j))/(w.a:ℂ)^3)
    (LengthChange.same_clover (β:=beta 1 w.a) (front_match (h j) (f v e))
      (front_margin (g j) (f v e)) U (p j))

theorem change_front (h : ∀ j, LengthChange.Match (A j) (D j))
    (g : ∀ j, margin r 2 (A j)) (f : Front T)
    (u : ‖avg w l p A (Board.join T T)‖ ≤ H) :
    dist (avg w l p D T) (avg w l p A T)^2 ≤ H * |LengthChange.price (beta 1 w.a) l a b r s| := by
  have z := LengthChange.change_bound (held w) l a b r s (piece w l p A T)
    ((cont ..).comp fill_cont)
  rw [same_front h g f,same_front (D:=A) (fun _ => ⟨rfl,rfl,rfl⟩) g f] at z
  have j := early_pack (LengthChange.count a b r r) g f w l p
  rw [dist_eq_norm]
  refine z.trans ((le_abs_self _).trans ?_)
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have q := square_identify (beta 1 w.a) l (LengthChange.count a b r r)
    (piece w l p A T) (pack w l p A T) j.2
  exact (congrArg abs q).le.trans ((Complex.abs_re_le_norm _).trans
    ((pair_norm _ _ _ _ f f).le.trans u))

#print axioms front_match
#print axioms same_front
#print axioms change_front

end YMCS.Marked.InfiniteBox.Discrete
