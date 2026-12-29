import SeriesCompose
import Rebase

namespace YMCS.AnalyticHistory
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution Finset
open scoped Classical
noncomputable section

variable {X J : Type*}

def trim : Series X →+ Series X where
  toFun F := F - atom 0 (entry 0 F)
  map_zero' := by
    rw [show entry 0 (0 : Series X) = 0 from map_zero (projection _),atom,
      AddMonoidAlgebra.single_zero,UniformSpace.Completion.coe_zero,sub_zero]
  map_add' F G := by rw [AbsoluteSeries.add,atom_add]; abel

lemma trim_eq (F : Series X) : trim F = F - atom 0 (entry 0 F) := rfl

theorem no_loss (ω : Weight (X →₀ ℕ)) (F : Series X) : cost ω (trim F) ≤ cost ω F := by
  refine (converges _ _).tsum_le_tsum ?_ (converges _ _)
  intro m
  have h : entry m (trim F) = entry m F - entry m (atom 0 (entry 0 F)) :=
    map_sub (projection m) _ _
  rw [h,readAtom]
  apply mul_le_mul_of_nonneg_left _ (pos _ _)
  split
  · next e => rw [← e,sub_self,norm_zero]; exact norm_nonneg _
  · rw [sub_zero]

theorem kills (c : ℂ) : trim (atom (0 : X →₀ ℕ) c) = 0 := by
  change atom (0 : X →₀ ℕ) c - atom 0 (entry 0 (atom (0 : X →₀ ℕ) c)) = 0
  rw [readAtom,if_pos rfl,sub_self]

lemma again (F : Series X) : trim (trim F) = trim F := by
  change trim (F - atom 0 (entry 0 F)) = trim F
  rw [map_sub,kills,sub_zero]

def pull (T : X → Series J) (h : ∀ i, ‖T i‖ ≤ 1) : Series X →+ Series J :=
  trim.comp (action T h)

theorem vacuum (T : X → Series J) (h : ∀ i, ‖T i‖ ≤ 1) (F : Series X) :
    pull T h (trim F) = pull T h F := by
  have e : pull T h (atom 0 (entry 0 F)) = 0 := by
    rw [pull,AddMonoidHom.comp_apply,on_const,kills]
  rw [trim_eq F,map_sub,e,sub_zero]

theorem together {Z : Type*} (T : X → Series J) (h : ∀ i, ‖T i‖ ≤ 1)
    (S : J → Series Z) (k : ∀ i, ‖S i‖ ≤ 1) (F : Series X) :
    pull S k (pull T h F) = pull (fun i => subst (T i) S) (fits T h S k) F := by
  change pull S k (trim (subst F T)) = _
  rw [vacuum]
  exact congrArg trim (compose T h S k F)

end
end YMCS.AnalyticHistory
