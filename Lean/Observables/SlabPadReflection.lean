import SlabPadShift

/-!
# A reflected half controls all subsets of the eight corners
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.Padding
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
variable {N : Shape} {o : Mesh 1} {k : ℤ} {a b j r s l n m t : ℕ} {u β H K : ℝ}
    {i : Axis} {T R : Finset Vertex}
variable {x : Site N} {z : ℂ}
open XJ.Match.Cross.Gram

lemma word_early (e : Cut N r) (g : margin r 2 x) (f : Front T)
    (u β : ℝ) (l : ℕ) (i : Axis) (z : ℂ) :
    Early e (word u β l i x z T) := by
  refine ⟨word_cont ..,fun U => prod_congr rfl fun v w => ?_⟩
  have d : margin r 2 (site x v) := by simpa [margin,site,f v w] using g
  rw [local_patch e _ _ _ _ _ d]

lemma reflect_word (u β : ℝ) (l : ℕ) (i : Axis) (x : Site N)
    (q : conj z = z) (f : Front T) (g : Front R) :
    innerRP β l (word u β l i x z T) (word u β l i x z R) =
      value u β l i x z (Board.join T R) := by
  have h : parity 2 (diag i) = 1 := by simp [parity,Cyclic.diag]
  unfold innerRP value word Board.join
  simp only [prod_union (Board.disjoint f g),
    prod_image (flip_inj 2).injOn,site_flip,map_prod,map_add,local_mirror,h,one_mul,q]

lemma join_count (f : Front T) (g : Front R) : (Board.join T R).card = T.card + R.card := by
  rw [Board.join,card_union_of_disjoint (Board.disjoint f g),card_image_of_injective _ (flip_inj _)]

lemma boxed_of_front (v : 0 ≤ β) (e : Cut N r) (g : margin r 2 x) (p : 0 ≤ H)
    (f : ∀ T, Front T →
      (innerRP β l (word u β l i x 0 T) (word u β l i x 0 T)).re ≤ (H^T.card)^2) :
    Boxed u β l i x H := by
  have h (T : Finset Vertex) (d : Front T) : normRP β l (word u β l i x 0 T) ≤ H^T.card := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [(word_early e g d u β l i 0).square v l]
    exact f T d
  intro A
  have y : Board.join (frontPart false A) (frontPart true A) = A := by
    ext j
    rw [join_parts,copy_mem]
    cases j 2 <;> simp
  have a := part_front false A
  have b := part_front true A
  rw [← y,← reflect_word _ _ _ _ _ (map_zero _) a b,join_count a b,pow_add]
  exact (rp_schwarz v l (word_early e g a u β l i 0)
    (word_early e g b u β l i 0)).trans
    (mul_le_mul (h _ a) (h _ b) (Real.sqrt_nonneg _) (by positivity))

#print axioms word_early
#print axioms reflect_word
#print axioms join_count
#print axioms boxed_of_front

end YMCS.Marked.Padding
