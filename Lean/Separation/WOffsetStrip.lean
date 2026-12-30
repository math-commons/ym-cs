import WOffsetDates
import WOffsetBill
/-! One strip estimate for two unequal spatial squares at every allowed time lag. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Profile
variable {N : Shape} {β : ℝ} {k r n a b : ℕ}

namespace StripFrame
variable {P : StripFrame} {m : ℕ} {θ D : ℝ} {x y R : ℤ}

def strips (P : StripFrame) (β : ℝ) (k a b m : ℕ) (v : Plane.Base N) (x y u : ℤ) :=
  ![P.spread β k a v x u (m:=m), P.spread β k b (0:Plane.Base N) y 0 (m:=m)]

theorem averaged (A : Priced N β k a θ) (B : Priced N β k b θ) (lt : θ < 1)
    (cut : XJ.Cut (P.grid N) r) (z : 0 ≤ R) (lo : R ≤ x) (lo' : R ≤ y)
    (hi : x+(a:ℤ) ≤ r-R-1) (hi' : y+(b:ℤ) ≤ r-R-1) (v : Plane.Base N) (u : ℤ)
    (positive : 0 < m) (width : 2*(m-1) ≤ (N 2).val) (price : ((N 2).val:ℝ) ≤ m*D) :
    Smear β k (P.strips β k a b m v x y u) R r (major θ (N 2).val) (charge θ D) where
  cont i l := by
    fin_cases i
    · exact P.spread_cont a v x u l
    · exact P.spread_cont b 0 y 0 l
  support i l := by
    fin_cases i
    · exact P.spread_slab cut v u z lo hi l
    · exact P.spread_slab cut 0 0 z lo' hi' l
  nonneg := major_nonneg θ (N 2).val
  cost t _ i j l := by
    fin_cases i
    · exact P.spread_control A v x u t j l width
    · exact P.spread_control B 0 y 0 t j l width
  bill := window_cost (N 2).pos positive A.cool.power.le lt price

/-- Coordinates for the normal axis in integer lifts. -/
structure Room (P : StripFrame) (N : Shape) (a b : ℕ) (R d : ℤ) : Prop where
  nonneg : 0 ≤ R
  space : ∃ r : ℕ, XJ.Cut (P.grid N) r ∧
    (a:ℤ)+2*R+2 ≤ r+1 ∧ (b:ℤ)+2*R+2 ≤ r+1 ∧
    2*R ≤ d-b ∧ 2*R+4 ≤ 2*((r:ℤ)+1)-a-d

theorem witness (A : Priced N β k a θ) (B : Priced N β k b θ) (lt : θ < 1)
    {d : ℤ} (gap : Room P N a b R d) (v : Plane.Base N) (u h : ℤ)
    (positive : 0 < m) (width : 2*(m-1) ≤ (N 2).val) (price : ((N 2).val:ℝ) ≤ m*D)
    {ε : ℝ} (close : ∀ w : Plane.Base N, ∀ i j : Fin m,
      ‖read β k a b w u - read β k a b w (u+i.val-j.val)‖ ≤ ε) :
    Witness R h ε (charge θ D) (read β k a b (P.offset v (d+h)) u)
      (read β k a b (P.offset v d) u) := by
  obtain ⟨z,r,g,h₁,h₂,h₃,h₄⟩ := gap
  obtain ⟨x,y,e,l,l',s,s'⟩ := split_gap h₁ h₂ h₃ (by omega)
  have sum : x+y+(b:ℤ)=d := by omega
  refine ⟨P.grid N,β,k,r,m,P.strips β k a b m v x y u,major θ (N 2).val,
    P.even A.box,A.inv,g,positive,averaged A B lt g z l l' s s' v u positive width price,?_,?_⟩
  · intro i j
    change ‖_ - XJ.innerRP β k (moveField (h-1) (P.spread β k a v x u i))
      (P.spread β k b (0:Plane.Base N) y 0 j)‖ ≤ _
    rw [spread_mixed P A.box A.inv,sum]
    exact close _ _ _
  intro i j
  change ‖_ - XJ.innerRP β k (moveField (0-1) (P.spread β k a v x u i))
    (P.spread β k b (0:Plane.Base N) y 0 j)‖ ≤ _
  rw [spread_mixed P A.box A.inv,sum,add_zero]
  exact close _ _ _

end StripFrame

#print axioms StripFrame.averaged
#print axioms StripFrame.witness

end YMCS.Torus.WilsonLoop.Time.Separation
