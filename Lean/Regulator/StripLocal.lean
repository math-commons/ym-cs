import StripReach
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

lemma OnWords.after {U V : Field M} {x : Site M} {m : ℕ} (h : OnWords x n U V)
    (p : List Dir) (hp : p.length + m ≤ n) :
    OnWords ((links U).endAt x p) m U V := by
  intro q hq i
  rw [show (links U).endAt ((links U).endAt x p) q = (links U).endAt x (p++q) by
    simp [Links.endAt,add_assoc]]
  exact h _ (by simp;omega) i

lemma OnWords.predicts {U V : Field (fine l M)} {x : Site M}
    (h : OnWords (Cells.start l x) (13*l.val) U V) (i : Axis) :
    Vacuum.predict l M U (x,i) = Vacuum.predict l M V (x,i) := by
  apply Subtype.ext
  change Cells.predict l M U x i = Cells.predict l M V x i
  have j : (fun r => ((links U).along (Cells.start l x) (staple l i r)).val) =
      (fun r => ((links V).along (Cells.start l x) (staple l i r)).val) :=
    funext fun r => congrArg Subtype.val (h.path _ (MeanSeries.staple_length l i r))
  have p := h.path (TreeQuotient.segment i l.val) (by simp [TreeQuotient.segment])
  unfold staple at j
  simp only [Cells.predict,prediction,j,p]

lemma OnWords.push {U V : Field (fine l M)} {x : Site M}
    (h : OnWords (Cells.start l x) (l.val*n + 13*l.val) U V) (Z : Field M) :
    OnWords x n (Z * Vacuum.predict l M U) (Z * Vacuum.predict l M V) := by
  intro p hp i
  obtain ⟨q,hq,e⟩ := reach_all U (Z * Vacuum.predict l M U) x p
  have j := h.after (m := 13*l.val) q (by rw [hq]; gcongr)
  rw [e] at j
  simp only [Pi.mul_apply,j.predicts]

lemma face_sees (r : ℝ) (e : Site M × Axis) : Sees (badFace r e) e.1 1 := by
  intro U V h
  have a (i : Axis) : U (e.1,i) = V (e.1,i) := by
    simpa [Links.endAt] using h [] (by decide) i
  have b (i j : Axis) : U (step e.1 i,j) = V (step e.1 i,j) := by
    simpa [Links.endAt,links,step] using h [(i,false)] (by simp) j
  simp only [badFace,Test.restrict,Set.indicator,Set.mem_setOf_eq,face,a,b,Test.sure]

end
end YMCS.Torus.Vacuum.Forest
