import WOffsetClock
import WilsonRidgeBand
/-! Discrete Lipschitz bound uniform in the relative spatial position. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Profile
variable {N : Shape} {β : ℝ} {k r n a b : ℕ}

variable {θ c : ℝ} {x R u h : ℤ}

structure TimeRoom (N : Shape) (R u : ℤ) : Prop where
  nonneg : 0 ≤ R
  space : ∃ r : ℕ, XJ.Cut N r ∧ 2*R+2 ≤ (r:ℤ)+1 ∧ 2*R ≤ u ∧ 2*R+4 ≤ 2*((r:ℤ)+1)-u

lemma tick_price (A : Priced N β k a θ) (cut : XJ.Cut N r)
    (lo : R ≤ x) (hi : x ≤ r-R-1) (p : 0 < c) (price : c * (N 2).val ≤ (R:ℝ))
    (v : Plane.Base N) (t : ℤ) (b : |t| ≤ R) :
    (XJ.innerRP β k (moveField (t-1) (tick β k a v x)) (tick β k a v x)).re ≤
      modulus θ c := by
  rw [tick_read A.box A.inv,sub_self,StripFrame.read,place_origin,across_re A.box A.inv]
  apply A.cool.bounded p
  have e : (N 2).val = r+1+r+1 := cut
  have w : 0 < ((N 2).val:ℝ) := by exact_mod_cast (N 2).pos
  rw [abs_le] at b
  constructor
  · apply (le_div_iff₀ w).mpr
    exact price.trans (by exact_mod_cast (show R ≤ x+x+t by omega))
  apply (div_le_iff₀ w).mpr
  have s : ((x+x+t:ℤ):ℝ) + (R:ℝ) ≤ ((N 2).val:ℝ) := by
    exact_mod_cast (show x+x+t+R ≤ ((N 2).val:ℤ) by omega)
  linarith only [s,price]

theorem time_motion (A : Priced N β k a θ) (B : Priced N β k b θ)
    (d : TimeRoom N R u) (p : 0 < c) (price : c * (N 2).val ≤ (R:ℝ))
    (v : Plane.Base N) (l : 1 ≤ n) (w : (n:ℤ)*|h| ≤ R) :
    ‖StripFrame.read β k a b v u - StripFrame.read β k a b v (u+h)‖ ≤
      2*modulus θ c / n := by
  obtain ⟨z,r,g,s,i,j⟩ := d
  obtain ⟨x,y,e,lx,ly,hx,hy⟩ := split_gap (a:=0) (b:=0) (r:=r)
    (by omega) (by omega) i (by omega)
  rw [add_zero] at hx hy
  let F := ![tick β k a v x,tick β k b (0:Plane.Base N) y]
  have cont (i : Fin 2) : Continuous (F i) := by
    fin_cases i
    · exact tick_cont _ _ _
    · exact tick_cont _ _ _
  have support (i : Fin 2) : Slab R (r-R-1) (F i) := by
    fin_cases i
    · exact tick_slab g _ z lx hx
    · exact tick_slab g _ z ly hy
  have cost (t : ℤ) (m : |t| ≤ R) (i : Fin 2) : (panel β k F t i i).re ≤ modulus θ c := by
    fin_cases i
    · exact tick_price A g lx hx p price v t m
    · exact tick_price B g ly hy p price 0 t m
  have G (t : ℤ) : panel β k F t 0 1 = StripFrame.read β k a b v (u+t) := by
    simpa only [sub_zero,e] using! tick_read (a:=a) (b:=b) (k:=k)
      A.box A.inv v 0 x y t
  have q := slab_motion A.box A.inv g cont support cost l w 0 1
  rw [G,G,add_zero,norm_sub_rev,mul_comm] at q
  exact (le_div_iff₀ (by positivity)).mpr q

#print axioms time_motion

end YMCS.Torus.WilsonLoop.Time.Separation
