import SlabPadChecks

/-!
# A finite word of reference-subtracted clovers and its reflected copies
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

def pack (w : Mesh 1) (l : ℕ) (p : Fin m → Label) (x : Fin m → Site N) (T : Finset Vertex)
    (U : Field N) := ∏ v ∈ T, ∏ j,
      Q w.a (beta 1 w.a) l w.ref (p j) (Board.site (x j) v) U

def avg (w : Mesh 1) (l : ℕ) (p : Fin m → Label) (x : Fin m → Site N) (T : Finset Vertex) :=
  expectation (beta 1 w.a) l (pack w l p x T)

lemma cont (w : Mesh 1) (l : ℕ) (p : Fin m → Label) (x : Fin m → Site N) (T : Finset Vertex) :
    Continuous (pack w l p x T) :=
  continuous_finsetProd _ fun _ _ => continuous_finsetProd _ fun _ _ =>
    ((Y_continuous ..).sub continuous_const).div_const _

lemma flipped (w : Mesh 1) (l : ℕ) (p : Label) (x : Site N) (U : Field N) :
    conj (Q w.a (beta 1 w.a) l w.ref p x (reflectField U)) =
      parity 2 p * Q w.a (beta 1 w.a) l w.ref p (reflectSite x) U := by
  have h : center (beta 1 w.a) l w.ref p = parity 2 p * center (beta 1 w.a) l w.ref p :=
    target_parity 2 _ _ (0 : Site (Torus.cube w.ref)) p
  have q : star (center (beta 1 w.a) l w.ref p) = center (beta 1 w.a) l w.ref p :=
    target_real _ _ p (0 : Site (Torus.cube w.ref))
  change star _ = _
  rw [Q,star_div₀,star_sub,Y_real,q,star_pow,Complex.star_def,Complex.conj_ofReal,
    reflectField,Y_mirror,Y_rev,Q,← mul_div_assoc,mul_sub]
  rw [← h]
  rfl

lemma early_pack (e : Cut N r) (g : ∀ j, margin r 2 (x j)) (f : Front T)
    (w : Mesh 1) (l : ℕ) (p : Fin m → Label) : Early e (pack w l p x T) := by
  refine ⟨cont ..,fun U => prod_congr rfl fun v h => prod_congr rfl fun j _ => ?_⟩
  have u : margin r 2 (Board.site (x j) v) := by
    simpa [margin,Board.site,f v h] using g j
  simp only [Q,Torus.Y,clover,leaf_same e U u]

lemma pair_norm (w : Mesh 1) (l : ℕ) (p : Fin m → Label) (x : Fin m → Site N)
    (f : Front T) (g : Front R) :
    ‖innerRP (beta 1 w.a) l (pack w l p x T) (pack w l p x R)‖ =
      ‖avg w l p x (Board.join T R)‖ := by
  have u (i : Fin m) : ‖parity 2 (p i)‖ = 1 := by unfold parity; split <;> simp
  unfold innerRP avg pack Board.join
  simp only [map_prod,flipped,prod_mul_distrib,prod_union (Board.disjoint f g),
    prod_image (flip_inj 2).injOn,site_flip,
    mul_left_comm _ (∏ _v ∈ R, ∏ j, parity 2 (p j)),Shell.LocalPhase.expect_factor]
  simp [norm_prod,u]


lemma held (w : Mesh 1) : 0 ≤ beta 1 w.a := by have := w.pos; unfold beta; positivity

def Cap (w : Mesh 1) (l : ℕ) (p : Fin m → Label) (x : Fin m → Site N) (H : ℝ) :=
  ∀ T, ‖avg w l p x T‖ ≤ H

lemma cap_of_front (e : Cut N r) (g : ∀ j, margin r 2 (x j)) (q : 0 ≤ H)
    (h : ∀ T, Front T →
      (innerRP (beta 1 w.a) l (pack w l p x T) (pack w l p x T)).re ≤ H) :
    Cap w l p x H := by
  have u (T) (f : Front T) : normRP (beta 1 w.a) l (pack w l p x T) ≤ √H := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [(early_pack e g f w l p).square (held w) l,Real.sq_sqrt q]
    exact h _ f
  intro A
  have y : Board.join (frontPart false A) (frontPart true A) = A := by
    ext j
    rw [join_parts,copy_mem]
    cases j 2 <;> simp
  have a := part_front false A
  have b := part_front true A
  rw [← y,← pair_norm _ _ _ _ a b]
  exact (rp_schwarz (held w) l (early_pack e g a w l p)
    (early_pack e g b w l p)).trans
    ((mul_le_mul (u _ a) (u _ b) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt q))

#print axioms cont
#print axioms flipped
#print axioms early_pack
#print axioms pair_norm
#print axioms held
#print axioms cap_of_front

end YMCS.Marked.InfiniteBox
