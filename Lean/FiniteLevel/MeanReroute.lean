import MeanLaw
/-!
# Changing an interior section of a spatial contour without charging the unchanged links
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop.Average
open LatticePaths Vacuum Bridge
open YMCS.Marked.FiniteLevel.FiveBox
open SiteCut SiteCut.MomentCap
variable {N : Shape} {d : ℕ} {β : ℝ} {l : ℕ}


variable {A B : Spatial N} {p q r t : List Dir} {m : ℕ}

lemma replace_section (x : Site N)
    (eq : (randomLinks N).endAt ((randomLinks N).endAt x p) r =
          (randomLinks N).endAt ((randomLinks N).endAt x p) t)
    (u : Patch N (route ((randomLinks N).endAt x p) r)
      (route ((randomLinks N).endAt x p) t) m) :
    Patch N (route x (p++r++q)) (route x (p++t++q)) m := by
  have y (r : List Dir) : (randomLinks N).endAt x (p++r) =
      (randomLinks N).endAt ((randomLinks N).endAt x p) r := by simp [Links.endAt,add_assoc]
  simp only [route,Links.join,y,eq]
  exact Patch.insert _ _ u

lemma exchange_section (x : Site N) :
    Patch N (route x (p++(r++t)++q)) (route x (p++(t++r)++q)) (r.length*t.length) := by
  apply replace_section x _ (Patch.exchange _ r t)
  simp [Links.endAt,add_comm]

theorem Between.exchange (start : A.point = B.point)
    (a : A.word = p++(r++t)++q) (b : B.word = p++(t++r)++q) :
    Between A B (r.length*t.length) := by
  apply between_routes
  rw [a,b,start]
  exact exchange_section _

theorem Between.detour (start : A.point = B.point)
    (a : A.word = p++r++q) (b : B.word = p++q) (v : (links (1:Field N)).balanced r)
    (closed : (randomLinks N).endAt ((randomLinks N).endAt B.point p) r =
        (randomLinks N).endAt B.point p) :
    Between A B (r.length^2) := by
  apply between_routes
  rw [a,b,start]
  have z : (randomLinks N).endAt ((randomLinks N).endAt B.point p) r =
      (randomLinks N).endAt ((randomLinks N).endAt B.point p) [] := by
    rw [closed]
    simp [Links.endAt]
  have w := replace_section (q:=q) B.point z (Patch.close _ r v)
  simpa only [List.append_nil] using w

#print axioms replace_section
#print axioms exchange_section
#print axioms Between.exchange
#print axioms Between.detour

end YMCS.Torus.WilsonLoop.Average
