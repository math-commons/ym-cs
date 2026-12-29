import PatchScalar

/-!
# Commuting two paths up to a common curvature factor
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Slice YMCS.Torus.Vacuum.Slice.Continuation
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.AbsoluteComposition YMCS.SpatialCost YMCS.Evaluation
open YMCS.MeanSeries YMCS.Ward.Path
variable {k : ℤ} {l : ℕ+} {τ : ℝ} {p : Setup l τ k}
variable {α : Type} {m n q : ℕ} {i j : Color}

variable {R : Family p α} {f g : Scalars R} {A B C D : Blocks R} {U V W Z : Spins R}

variable {K L : Spins R}


structure WithFlux (R : Family p α) (K U V : Spins R) : Prop where
  small : CloseToOne R 4 K
  first : CloseToOne R 2 U
  second : CloseToOne R 2 V
  eq : Agrees R 5 U (K*V)

lemma no_flux (x : CloseToOne R 2 U) : WithFlux R 1 U U := by
  refine ⟨close_one _ _,x,x,?_⟩
  rw [one_mul]
  exact agrees_self _ _

lemma WithFlux.of_relative (x : CloseToOne R 4 K) (u : CloseToOne R 2 U)
    (v : CloseToOne R 2 V) (h : Agrees R 5 (U*V⁻¹) K) : WithFlux R K U V := by
  refine ⟨x,u,v,?_⟩
  simpa only [mul_assoc,inv_mul_cancel,mul_one] using h.right v

lemma WithFlux.relative (x : WithFlux R K U V) : Agrees R 5 (U*V⁻¹) K := by
  simpa only [mul_assoc,mul_inv_cancel,mul_one] using x.eq.right x.second.inv

lemma WithFlux.right (h : WithFlux R K U V) (w : CloseToOne R 2 W) :
    WithFlux R K (U*W) (V*W) := by
  refine ⟨h.small,h.first.mul w,h.second.mul w,?_⟩
  rw [← mul_assoc]
  exact h.eq.right w

lemma WithFlux.left (h : WithFlux R K U V) (w : CloseToOne R 2 W) :
    WithFlux R K (W*U) (W*V) := by
  refine ⟨h.small,w.mul h.first,w.mul h.second,(h.eq.left w).trans ?_⟩
  rw [← mul_assoc,← mul_assoc]
  exact ((w.flip h.small).weaken (by decide : 5 ≤ 2+4)).right h.second

lemma WithFlux.trans (x : WithFlux R K U V) (y : WithFlux R L V W) :
    WithFlux R (K*L) U W := by
  refine ⟨x.small.mul y.small,x.first,y.second,x.eq.trans ?_⟩
  rw [mul_assoc]
  exact y.eq.left x.small

lemma WithFlux.mul (x : WithFlux R K U V) (y : WithFlux R L W Z) :
    WithFlux R (K*L) (U*W) (V*Z) := (x.right y.first).trans (y.left x.second)

lemma WithFlux.reverse (x : WithFlux R K U V) : WithFlux R K⁻¹ U⁻¹ V⁻¹ := by
  refine ⟨x.small.inv,x.first.inv,x.second.inv,x.eq.inv.trans ?_⟩
  rw [mul_inv_rev]
  exact (x.second.inv.flip x.small.inv).weaken (by decide)

lemma WithFlux.cancel {U' V' : Spins R} (x : WithFlux R K U V) (y : WithFlux R K U' V')
    (w : WithFlux R L V V') : WithFlux R L U U' := by
  refine ⟨w.small,x.first,y.first,(x.trans w).eq.trans ?_⟩
  rw [mul_assoc]
  refine Agrees.trans ?_ (y.eq.symm.left w.small)
  rw [← mul_assoc,← mul_assoc]
  exact ((x.small.flip w.small).weaken (by decide : 5 ≤ 4+4)).right y.second

#print axioms no_flux
#print axioms WithFlux.of_relative
#print axioms WithFlux.relative
#print axioms WithFlux.right
#print axioms WithFlux.left
#print axioms WithFlux.trans
#print axioms WithFlux.mul
#print axioms WithFlux.reverse
#print axioms WithFlux.cancel

end YMCS.Marked.XJ.Match.Compatible.LocalLift
