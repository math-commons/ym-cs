import StripCorners
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

namespace Coupling
variable {x : Site M} {y : Site N} {U : Field M} {V : Field N} {g : Test N}

/-- One common tested function at an arbitrary site on two tori. -/
structure Twin (x : Site M) (y : Site N) (n : ℕ) (f : Test M) (g : Test N) : Prop where
  left : FrameTest f
  right : FrameTest g
  first : Sees f x n
  second : Sees g y n
  equal : ∀ U V, Match x y n U V → f.w U = g.w V

lemma twin_face (x : Site M) (y : Site N) (r : ℝ) (i : Axis) :
    Twin x y 1 (badFace r (x,i)) (badFace r (y,i)) := by
  refine ⟨face_frame _ _,face_frame _ _,face_sees _ _,face_sees _ _,?_⟩
  intro U V h
  have a (j : Axis) : U (x,j) = V (y,j) := by
    simpa [Links.endAt] using h [] (by decide) j
  have b (j k : Axis) : U (step x j,k) = V (step y j,k) := by
    simpa [Links.endAt,links,step] using h [(j,false)] (by simp) k
  simp only [badFace,Test.restrict,Set.indicator,Set.mem_setOf_eq,face,a,b,Test.sure]

lemma Twin.enlarge {m : ℕ} (z : Twin x y n f g) (h : n ≤ m) : Twin x y m f g := by
  refine ⟨z.left,z.right,?_,?_,?_⟩
  · exact fun U V a => z.first U V fun p hp => a p (hp.trans h)
  · exact fun U V a => z.second U V fun p hp => a p (hp.trans h)
  · exact fun U V a => z.equal U V fun p hp => a p (hp.trans h)

theorem Twin.back (l : ℕ+) (hs : 0 ≤ s) (z : Twin x y n f g)
    (h : Tall (2*n+1) M) (t : Tall (2*n+1) N) :
    Twin (Cells.start l x) (Cells.start l y) (l.val*n + 13*l.val)
      (Test.back (Cut.whole l M) hs f) (Test.back (Cut.whole l N) hs g) := by
  refine ⟨z.left.back hs l,z.right.back hs l,z.first.back hs l,z.second.back hs l,?_⟩
  intro A B a
  rw [noise,noise]
  exact compare (x := x) (y := y) h t _ _ _ (fun U V j => z.equal _ _ (a.push j))

end Coupling

end
end YMCS.Torus.Vacuum.Forest
