import WOffsetCorner
/-! Move a reflected matrix entry back to an uncut unequal-square expectation. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Profile
variable {N : Shape} {β : ℝ} {k r n a b : ℕ}

lemma at_site (e : (N 2).val = endIndex n + 1) {G H : Field N → ℂ}
    (p : Continuous G) (q : Continuous H) (t : ℤ) :
    XJ.innerRP β k (moveField (t-1) G) H =
    expectation β k (fun U => conj (H ((origin e).mirror U)) * moveField t G U) := by
  have w := read_site (β:=β) (l:=k) (F:=![G,H]) e 0 1 t 0 q (Mixed.translate_cont _ p)
  rw [add_zero,add_zero] at w
  have z (U : Field N) : moveField 0 H U = H U := by
    have y : Plane.join (0:Plane.Base N) ((0:ℤ):Stamp N) = 0 := by
      funext i; fin_cases i <;> simp [Plane.join] <;> rfl
    unfold moveField shiftBy
    rw [y]
    have s : Rigid.slide 0 U = U := by
      funext a;rcases a with ⟨x,i⟩
      change U (x+0,i) = _
      rw [add_zero]
    rw [s]
  refine w.trans ?_
  refine congrArg (expectation β k) (funext fun U => ?_)
  change conj (moveField 0 H _) * moveField t G _ = _
  rw [z]

namespace StripFrame
variable (P : StripFrame)

lemma reflect_pair (d : EvenBox N) (f : 1 ≤ β)
    (x y : Site N) (u v t : ℤ) :
    XJ.innerRP β k (moveField (t-1) (P.mark β k a x u)) (P.mark β k b y v) =
      positions β k a b (P.setAt x (u+t)) (P.setAt y (-v-b)) := by
  obtain ⟨_,e⟩ := P.even d 2
  rw [at_site e (P.mark_cont _ _ _) (P.mark_cont _ _ _) t]
  simp_rw [mark_mirror P e d f,mark_shift]
  let F := fun U => P.mark β k b y (-v-b) U * P.mark β k a x (u+t) U
  have c : Continuous F := (P.mark_cont _ _ _).mul (P.mark_cont _ _ _)
  have z := P.rotates.law (N:=N) (β:=β) (k:=k) c
  simp only [F,mark_input] at z
  exact z

end StripFrame

#print axioms at_site
#print axioms StripFrame.reflect_pair

end YMCS.Torus.WilsonLoop.Time.Separation
