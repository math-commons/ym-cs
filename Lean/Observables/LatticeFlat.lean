import LatticeUniform

/-!
# Reflection estimates with one side held fixed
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
open XJ hiding budget
open XJ.Match.Cross.Gram.Board
open XJ.Match hiding width
open LengthChange (Port rect count side mass)
open XJ.Match.Cross.Gram
open Shell.Unpaired hiding width
open Chart (dim)
open Stress (leafLog bareList bare_valid unitWeight)
variable {β ε α K H L R C η μ S : ℝ} {l : ℕ}
variable {n j m t s a b c u d r i : ℕ}
variable {T : Finset Vertex} {w : Mesh 1} {p : Fin m → Label}
variable {A : Fin m → Site (rect a b r r)} {D : Fin m → Site (rect a b r s)}
variable {ι : Type*} {φ : Filter ι} {G : ι → Mesh 1} {N M J : ι → ℕ}
variable {P : Pattern m} {Q E : Finset Vertex → Prop}
variable {N₀ : Shape} {x₀ : Fin m → Site N₀} {v : Axis}
variable {B : Fin m → Site (rect a b t t)}

lemma Flat.part (u : v ≠ 2) (h : Flat v T) (b : Bool) : Flat v (frontPart b T) := by
  intro z e
  have a := copy_mem.mp (mem_filter.mp e).1
  split at a
  · exact h _ a
  simpa only [Board.flip,u,if_false] using h _ a

lemma Flat.cap (u : v ≠ 2) (h : Flat v T) (e : Cut N₀ r) (g : ∀ j, margin r 2 (x₀ j))
    (q : 0 ≤ H) (d : ∀ T, Front T → Flat v T →
      (innerRP (beta 1 w.a) l (pack w l p x₀ T) (pack w l p x₀ T)).re ≤ H) :
    ‖avg w l p x₀ T‖ ≤ H := by
  have a (T) (f : Front T) (b : Flat v T) :
      normRP (beta 1 w.a) l (pack w l p x₀ T) ≤ √H := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [(early_pack e g f w l p).square (held w) l,Real.sq_sqrt q]
    exact d _ f b
  have y : Board.join (frontPart false T) (frontPart true T) = T := by
    ext j
    rw [join_parts,copy_mem]
    cases j 2 <;> simp
  have b := part_front false T
  have c := part_front true T
  rw [← y,← pair_norm _ _ _ _ b c]
  exact (rp_schwarz (held w) l (early_pack e g b w l p)
    (early_pack e g c w l p)).trans
    ((mul_le_mul (a _ b (h.part u false)) (a _ c (h.part u true)) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt q))

theorem Flat.pad (u : v ≠ 2) (z : Flat v T) (e : t = r+1+s) (h : ∀ j, Together (A j) (B j))
    (g : ∀ j, margin r 2 (A j)) (q : 0 ≤ H) (d : ∀ T, Flat v T → ‖avg w l p A T‖ ≤ H) :
    ‖avg w l p B T‖ ≤ Padding.factor (beta 1 w.a) l a b r s t * H := by
  have y := factor_pos (held w) l a b r s t
  refine z.cap u (LengthChange.count a b t t) (fun j => long_margin e (h j) (g j))
    (mul_nonneg y.le q) fun T f c => ?_
  have o := square_pad (held w) l a b e (piece w l p A T) ((cont ..).comp fill_cont)
  have j := early_pack (LengthChange.count a b r r) g f w l p
  refine (square_identify _ _ _ _ _ (same_piece e h g f w l p)).symm.le.trans (o.trans ?_)
  apply mul_le_mul_of_nonneg_left _ y.le
  exact (square_identify _ _ _ _ _ j.2).le.trans ((Complex.re_le_norm _).trans
    ((pair_norm w l p A f f).le.trans (d _ (c.pair u))))

#print axioms Flat.part
#print axioms Flat.cap
#print axioms Flat.pad

end YMCS.Marked.InfiniteBox.Discrete
