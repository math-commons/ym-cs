import DilatedFixed

open Filter Finset Topology
open scoped Classical
namespace YMCS.ClassicalTail
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution Evaluation Degrees ImplicitRows
variable {I J Y : Type} [PseudoMetricSpace Y] [Finite Y]
    (p : I → Y) (q : J → Y) {r : ℝ} (hr : 0 ≤ r)
    {d K C ρ ε : ℝ}

variable {X Z : I → Series J} {T : J → Series J}
  {N U : I → Series (I ⊕ J)}

variable (s : 0 < ρ) (e : ρ ≤ 1)


variable (b : Rows q q hr (1/2) T) (y : ∀ j, dilate ρ (T j) = ρ • T j)
    (c : Rows p q hr (1/2) Z) (v : Stationary N T Z)
include s e b y c v

theorem at_large : Stationary N (ρ • T) (fun i => dilate ρ (Z i)) := by
  intro i
  have g := radial_subst s e (N i) (fun j => (row_norm _ _ _ _ (joins b c) j).trans
    (by norm_num))
  rw [← v i] at g
  refine g.trans (congrArg (subst (N i)) ?_)
  funext j
  cases j with
  | inl => rfl
  | inr j => exact y j

theorem reference [Fintype I]
    (n : Rows p (Sum.elim p q) hr (1/8) N)
    (a : Rows p q hr (1/2) X) (u : Stationary (rescaled ρ N) T X) :
    (fun i => dilate ρ (Z i)) = ρ • X :=
  equal p q hr n (scaled_half _ _ _ s e b) (radial_half _ _ _ s e c)
    (at_large p q hr s e b y c v)
    (scaled_half _ _ _ s e a) (at_small p q hr s e b a u)

end
end YMCS.ClassicalTail
