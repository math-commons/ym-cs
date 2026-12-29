import MeshFine
import StripeAssembly
import WilsonBoxes
/-!
# A one-sided Jensen test for the fixed-level theory
All measurements are made on five ordinary Wilson boxes. Only a coarse
count ceiling and one small positive combination of logs are required.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open ConvexMesh

structure Jensen (F : Logs) (r : ℕ) : Prop where
  count : exp (offset F) ≤ (r:ℝ)+1/8
  small : 1024*deficit F ≤ tolerance r

namespace Schedule
variable {B : Schedule} {l j r : ℕ} {c : Free.Span}

theorem multiplicities (m : Jensen (B.logs l j) r) (z : ConvexMesh.fine r ≤ B.count j) :
    |diff₁ (B.logs l j)| ≤ 100*deficit (B.logs l j) ∧
    |diff₂ (B.logs l j)| ≤ 100*deficit (B.logs l j) := by
  have e := B.deficit_nonneg l j
  have v := offset_split (B.rotation l j)
  have a := (B.positive_line l j 1 1).1
  have b := (B.positive_line l j 1 2).1
  have d := (B.positive_line l j 2 2).1
  have r1 : deficit (B.logs l j) ≤ 1/128 := by linarith only [m.small,tol_small r]
  have f := B.rounded_between l j (x:=1) (by decide) (by decide) r1
  have g := B.rounded_between l j (x:=2) (by decide) (by decide) r1
  rw [B.h_reverse l j (a:=2) (b:=1) (by decide) (by decide)] at g
  exact ⟨pin_two m.count (B.count_pos j) z e m.small
      ⟨a,by linarith only [v,a,b,d]⟩ ⟨b,by linarith only [v,a,b,d]⟩ f,
    pin_two m.count (B.count_pos j) z e m.small
      ⟨b,by linarith only [v,a,b,d]⟩ ⟨d,by linarith only [v,a,b,d]⟩ g⟩

theorem fit_jensen (m : Jensen (B.logs l j) r) (z : ConvexMesh.fine r ≤ B.count j) :
    Fit (B.logs l j) r := by
  obtain ⟨u,v⟩ := multiplicities m z
  exact recover (B.rotation l j) m.count m.small
    ⟨(B.positive_line l j 1 1).2,B.bend_le l j (by decide) (by decide) (by decide) (by decide)⟩
    ⟨(B.positive_line l j 1 3).2,B.bend_le l j (by decide) (by decide) (by decide) (by decide)⟩
    ⟨(B.positive_line l j 2 1).2,B.bend_le l j (by decide) (by decide) (by decide) (by decide)⟩ u v

lemma finer (B : Schedule) (r : ℕ) : ∀ᶠ j in atTop, ConvexMesh.fine r ≤ B.count j := by
  have a : Tendsto B.count atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_left _ (two_pos.trans_le B.many))
      (tendsto_pow_atTop_atTop_of_one_lt B.grows)
  exact (tendsto_natCast_atTop_atTop.comp a).eventually (eventually_ge_atTop (ConvexMesh.fine r))

def JensenTest (B : Schedule) (l r : ℕ) :=
  ∃ᶠ j in atTop, Jensen (B.logs l j) r

theorem JensenTest.boxes (h : B.JensenTest l r) : B.Boxes l r :=
  (h.and_eventually (B.finer r)).mono fun _ a => fit_jensen a.1 a.2

theorem JensenTest.plane (h : B.JensenTest l r) (p : 0 < r) :
    Constructed l := h.boxes.plane p

theorem JensenTest.gap (h : B.JensenTest l r) (p : 0 < r) (v : Ratio01 l c) :
    GapAt l r := h.boxes.gap p v

theorem JensenTest.short (h : B.JensenTest l r) (p : 0 < r) (v : Short01 l c) :
    GapAt l r := h.boxes.short p v

end Schedule

#print axioms Schedule.multiplicities
#print axioms Schedule.fit_jensen
#print axioms Schedule.finer
#print axioms Schedule.JensenTest.boxes
#print axioms Schedule.JensenTest.plane
#print axioms Schedule.JensenTest.gap
#print axioms Schedule.JensenTest.short

end FiveBox
end YMCS.Marked.FiniteLevel
