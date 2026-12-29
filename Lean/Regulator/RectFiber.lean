import RectMotionLaw
import RectSeparation
import SheetSize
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

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}
variable (a : Rect M N)

lemma Rect.degree_on_modes (l : ℕ+) :
    Gibbs.Sheets.Degree (a.slot (l := l)) a.degree := by
  obtain ⟨e,h⟩ := a.modes l
  rw [← a.finer_degree l]
  exact Gibbs.Sheets.of_split e h

lemma Rect.size_modes (l : ℕ+) :
    Fintype.card (Free l N) = Fintype.card (Free l M) * a.degree := by
  obtain ⟨e,_⟩ := a.modes l
  rw [Fintype.card_congr e,Fintype.card_prod,← a.finer_degree l]
  rfl

lemma Rect.same_sheet {x y : Site (fine l N)} (h : (a.finer l).project x =
    (a.finer l).project y) :
    ∃ g : Translation a, (g.finer l).turn x = y := by
  let f : a.Sheets → (a.finer l).Sheets :=
    fun u => ⟨Cells.start l u.val,by
      rw [AddMonoidHom.mem_ker,a.corner,show a.project u.val = 0 from u.property,cell_zero]⟩
  have u : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨?_,(a.finer_degree l).symm⟩
    intro p q e
    have y := congrArg (fun t => Cells.parent l N t.val) e
    exact Subtype.ext (by simpa only [f,parent_start] using y)
  let d : (a.finer l).Sheets := ⟨y-x,by rw [AddMonoidHom.mem_ker,map_sub,h,sub_self]⟩
  obtain ⟨r,b⟩ := u.2 d
  refine ⟨⟨r.val,r.property⟩,?_⟩
  change x + Cells.start l r.val = y
  rw [show Cells.start l r.val = y-x from congrArg Subtype.val b,add_sub_cancel]

lemma Rect.transitive {i j : Slice.Free l N} (h : a.slot i = a.slot j) :
    ∃ g : Translation a, g.alias l i = j := by
  have w := Prod.mk.inj (congrArg Subtype.val h)
  obtain ⟨g,tr⟩ := a.same_sheet w.1
  exact ⟨g,Subtype.ext (Prod.ext tr w.2)⟩

end Repeated

end
end YMCS.Torus.Vacuum.Forest
