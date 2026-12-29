import ShortRounding
/-!
# Upper residuals under the original count ceiling
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.WindowTest
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open FiveBox
open Torus.ShortTrace (Padded)
variable {B : Schedule} {l j t x y a b c i s n m r Q d : ℕ}
variable {U : Modes} {F : Logs} {p q u v ε : ℝ}
variable {L : ℕ} {C z : ℝ} {w Z : ℕ → ℝ}

open FiveBox.ConvexMesh
variable {f : ℕ → ℝ} {N H : ℕ}
open Corner (Edge Within)

lemma short_edges
    (n : exp (FiveBox.offset (B.logs l j)) ≤ (r:ℝ)+1/8)
    (m : deficit (B.logs l j) ≤ limit r)
    (z : ConvexMesh.fine r ≤ B.count j) :
    errorAt (B.logs l j) triple ≤ 520*limit r ∧
    errorAt (B.logs l j) sheet ≤ 520*limit r ∧
    errorAt (B.logs l j) cube ≤ 520*limit r := by
  obtain ⟨p,q,s⟩ := rows (B.rotation l j)
  obtain ⟨u,v⟩ := multiplicities n m z
  have a := (B.positive_line l j 1 1).2
  have b := (B.positive_line l j 1 3).2
  have d := (B.positive_line l j 2 1).2
  have e := B.bend_le l j (x:=1) (y:=1) (by decide) (by decide) (by decide) (by decide)
  have f := B.bend_le l j (x:=1) (y:=3) (by decide) (by decide) (by decide) (by decide)
  have g := B.bend_le l j (x:=2) (y:=1) (by decide) (by decide) (by decide) (by decide)
  refine ⟨?_,?_,?_⟩ <;> linarith only [m,p,q,s,abs_le.mp u,abs_le.mp v,a,b,d,e,f,g]

def entryPrice (r : ℕ) := 7*(1040*((r:ℝ)+1)*limit r)

lemma initial
    (n : exp (FiveBox.offset (B.logs l j)) ≤ (r:ℝ)+1/8)
    (m : deficit (B.logs l j) ≤ limit r)
    (z : ConvexMesh.fine r ≤ B.count j) :
    Local (B.logs l j) (FiveBox.bulk (B.logs l j)) (exp (FiveBox.offset (B.logs l j)))
      (entryPrice r) 3 := by
  let F := B.logs l j
  have h : 0 ≤ limit r := by unfold limit; positivity
  have e {s : Shape3} (b : errorAt F s ≤ 520*limit r) :
      value F (FiveBox.bulk F) s ≤ exp (FiveBox.offset F) + 1040*((r:ℝ)+1)*limit r := by
    have y := exp_le_exp.mpr
      (show F s-FiveBox.bulk F*vol s ≤ FiveBox.offset F + 520*limit r by
        unfold errorAt at b; linarith only [b])
    have w := Five.exp_estimate (by positivity : 0 ≤ 520*limit r)
      (by linarith only [low r] : 520*limit r ≤ 1/2)
    rw [exp_add] at y
    change exp (FiveBox.offset F) ≤ _ at n
    unfold value
    linarith only [y,mul_le_mul_of_nonneg_left w (exp_pos (FiveBox.offset F)).le,
      mul_le_mul_of_nonneg_right n h,h]
  have d : errorAt F little ≤ 520*limit r := by
    rw [errorAt,show vol little = 1 by norm_num [vol,little],FiveBox.offset,mul_one,sub_self]
    positivity
  obtain ⟨a,b,c⟩ := short_edges n m z
  unfold entryPrice
  refine around ⟨e d,e a,e b,e c⟩ (by decide : 2+2=3+1) (by positivity) ?_
  exact (congrArg exp (show FiveBox.offset F = F (2,2,2)-FiveBox.bulk F*vol (2,2,2) by
    norm_num [FiveBox.offset,FiveBox.bulk,big,vol]; ring)).le

#print axioms short_edges
#print axioms initial

end YMCS.Marked.FiniteLevel.WindowTest
