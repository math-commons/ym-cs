import StripNoise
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

def stretch (l : ℕ+) (p : List Dir) := p.flatMap (List.replicate l.val)

lemma stretches (l : ℕ+) (p : List Dir) : (stretch l p).length = l.val*p.length := by
  induction p with
  | nil => simp [stretch]
  | cons a p ih =>
    unfold stretch at *
    rw [List.flatMap_cons,List.length_append,List.length_replicate,ih,
      List.length_cons,Nat.mul_succ,add_comm]

variable {A : Field (fine l M)} {B₀ : Field (fine l N)}

lemma step_end (A : Field (fine l M)) (V : Field M) (x : Site M) (a : Dir) :
    (links A).endAt (Cells.start l x) (List.replicate l.val a) =
      Cells.start l (x + (links V).shift a) := by
  rcases a with ⟨i,b⟩
  cases b
  · exact segment_end A x i
  · let y := x + (links V).shift (i,true)
    have w : step y i = x := by simp [y,links,step]
    have t := ((links A).reverse_along (Cells.start l y) (TreeQuotient.segment i l.val)).2
    rw [segment_end,w] at t
    simp only [TreeQuotient.segment,Links.backward,List.reverse_replicate,
      List.map_replicate] at t
    exact t

lemma stretch_end (A : Field (fine l M)) (V : Field M) (x : Site M) (p : List Dir) :
    (links A).endAt (Cells.start l x) (stretch l p) = Cells.start l ((links V).endAt x p) := by
  induction p generalizing x with
  | nil => simp [stretch,Links.endAt]
  | cons a p ih =>
    have j (q r : List Dir) : (links A).endAt (Cells.start l x) (q++r) =
        (links A).endAt ((links A).endAt (Cells.start l x) q) r := by simp [Links.endAt,add_assoc]
    rw [show stretch l (a::p) = List.replicate l.val a ++ stretch l p from List.flatMap_cons,
      j,step_end A V,ih,Links.start]

lemma Match.after {m : ℕ} (h : Match x y n U V)
    (p : List Dir) (hp : p.length + m ≤ n) :
    Match ((links U).endAt x p) ((links V).endAt y p) m U V := by
  intro q hq i
  simpa only [Links.endAt,List.map_append,List.sum_append,add_assoc] using
    h (p++q) (by simp; omega) i

lemma Match.predicts
    (h : Match (Cells.start l x) (Cells.start l y) (13*l.val) A B₀) (i : Axis) :
    Vacuum.predict l M A (x,i) = Vacuum.predict l N B₀ (y,i) := by
  apply Subtype.ext
  change Cells.predict l M A x i = Cells.predict l N B₀ y i
  have j : (fun r => ((links A).along (Cells.start l x) (staple l i r)).val) =
      (fun r => ((links B₀).along (Cells.start l y) (staple l i r)).val) :=
    funext fun r => congrArg Subtype.val (h.path _ (MeanSeries.staple_length l i r))
  have p := h.path (TreeQuotient.segment i l.val) (by simp [TreeQuotient.segment])
  unfold staple at j
  simp only [Cells.predict,prediction,j,p,grid]

lemma Match.push
    (h : Match (Cells.start l x) (Cells.start l y) (l.val*n + 13*l.val) A B₀)
    (q : Match x y n U V) :
    Match x y n (U * Vacuum.predict l M A) (V * Vacuum.predict l N B₀) := by
  intro p hp i
  have j := h.after (m := 13*l.val) (stretch l p) (by rw [stretches]; gcongr)
  rw [stretch_end A U,stretch_end B₀ V] at j
  exact congrArg₂ (· * ·) (q p hp i) (j.predicts i)

end Coupling

end
end YMCS.Torus.Vacuum.Forest
