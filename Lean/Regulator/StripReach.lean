import UncutChain
import SeriesWords
import ForwardSegment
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

/-- Locality is defined on the torus, allowing repeated visits and seams. -/
def OnWords (x : Site M) (n : ℕ) (U V : Field M) : Prop :=
  ∀ p : List Dir, p.length ≤ n → ∀ i, U ((links U).endAt x p,i) = V ((links U).endAt x p,i)

def Sees (f : Test M) (x : Site M) (n : ℕ) :=
  ∀ U V, OnWords x n U V → f.w U = f.w V

lemma OnWords.path {U V : Field M} {x : Site M} (h : OnWords x n U V)
    (p : List Dir) (hp : p.length ≤ n) :
    (links U).along x p = (links V).along x p := by
  induction p generalizing n x with
  | nil => rfl
  | cons a p ih =>
    simp only [List.length_cons] at hp
    have w : (links U).U x a = (links V).U x a := by
      rcases a with ⟨i,b⟩
      cases b
      · simpa [Links.endAt,links] using h [] (by simp) i
      · simpa [Links.endAt,links,sub_eq_add_neg] using congrArg Inv.inv
          (h [(i,true)] (by simp; omega) i)
    rw [Links.along,Links.along,w]
    refine congrArg ((links V).U x a * ·) (ih (n := p.length) ?_ le_rfl)
    intro q hq i
    rw [← Links.start]
    exact h (a :: q) (by simp; omega) i

lemma reach_one (U : Field (fine l M)) (V : Field M) (x : Site M) (a : Dir) :
    ∃ q : List Dir, q.length = l.val ∧
      (links U).endAt (Cells.start l x) q = Cells.start l (x + (links V).shift a) := by
  rcases a with ⟨i,b⟩
  cases b
  · exact ⟨TreeQuotient.segment i l.val, by simp [TreeQuotient.segment], segment_end U x i⟩
  · let y := x + (links V).shift (i,true)
    have w : step y i = x := by simp [y,links,step]
    refine ⟨(links U).backward (TreeQuotient.segment i l.val),by simp [Links.backward,TreeQuotient.segment],?_⟩
    have t := ((links U).reverse_along (Cells.start l y) (TreeQuotient.segment i l.val)).2
    rw [segment_end,w] at t
    exact t

lemma reach_all (U : Field (fine l M)) (V : Field M) (x : Site M) (p : List Dir) :
    ∃ q : List Dir, q.length = l.val*p.length ∧
      (links U).endAt (Cells.start l x) q = Cells.start l ((links V).endAt x p) := by
  induction p generalizing x with
  | nil => exact ⟨[],by simp,by simp [Links.endAt]⟩
  | cons a p ih =>
    obtain ⟨q,hq,e⟩ := reach_one U V x a
    obtain ⟨w,hw,j⟩ := ih (x + (links V).shift a)
    refine ⟨q ++ w,by rw [List.length_append,hq,hw,List.length_cons,Nat.mul_succ,add_comm],?_⟩
    rw [show (links U).endAt (Cells.start l x) (q ++ w) =
        (links U).endAt ((links U).endAt (Cells.start l x) q) w by simp [Links.endAt,add_assoc],
      e,j,Links.start]

end
end YMCS.Torus.Vacuum.Forest
