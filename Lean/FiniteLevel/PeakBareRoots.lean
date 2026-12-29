import PeakBareFace
/-!
# The affected face roots cost at most four times the number of sites
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
open YMCS.Torus.Prediction
variable {M : Shape} {U : Field M} {o x y : Site M} {i j : Axis} {g f : SU}
variable {h t s r a b c l K G L R m q : ℝ} {n N : ℕ}
variable {u v w z : Colour.Triple} {X Y A B : Block}
variable {F : Axis → Uniform M} {V : Axis → Sections M}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)} {paths : Axis → List (Tap Axis)}
variable {D E H B₀ : Axis → Uniform M} {δ : ℝ}
variable {J d : ℝ} {W : Field M} {A₀ : Field M → ℝ}
variable {χ : Site M → ℝ} {Y₀ : Field M}
variable {g₀ g₁ f₀ f₁ : SU}
variable {T : Finset (Site M)}
open Filter
open scoped Topology

def roots (T : Finset (Site M)) :=
  T ∪ univ.biUnion (fun i : Axis => T.image (fun x => Lattice.prior x i))

theorem Agrees.roots (a : Agrees T U W) : CoversFaces (Lattice.roots T) U W := by
  intro x hx i
  rw [Lattice.roots,mem_union,not_or] at hx
  refine ⟨a x hx.1 i,fun j => a _ (fun e => hx.2 ?_) i⟩
  exact mem_biUnion.mpr ⟨j,mem_univ j,mem_image.mpr
    ⟨_,e,show Lattice.prior (Torus.step x j) j = x from add_sub_cancel_right x (Prediction.d M j)⟩⟩

theorem roots_card (T : Finset (Site M)) : (roots T).card ≤ 4*T.card := by
  unfold roots
  refine (card_union_le _ _).trans (add_le_add le_rfl card_biUnion_le |>.trans ?_)
  refine (add_le_add le_rfl (sum_le_sum (fun _ _ => card_image_le))).trans ?_
  rw [sum_const,card_univ,show Fintype.card Axis = 3 by decide,smul_eq_mul]
  omega

lemma CoversFaces.face_eq (p : CoversFaces T U W) (hx : x ∉ T) (i j : Axis) :
    Torus.face W x i j = Torus.face U x i j := by
  rw [Torus.face,Torus.face,(p x hx i).1,(p x hx j).1,(p x hx j).2 i,(p x hx i).2 j]

#print axioms Agrees.roots
#print axioms roots_card
#print axioms CoversFaces.face_eq

end YMCS.Peak.Lattice
