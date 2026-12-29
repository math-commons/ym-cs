import BoxRealRead

/-!
# Simultaneous control of reflected norms and period differences
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
open BoxControl (priceAt price_limit small cheap)
variable {Z₀ : Period → ℝ} {z : ℝ}
variable {A B D : Beam} {u v M : ℝ}
open Five.Exterior.LimitRank (pref Fast)

lemma stretch (q : 0 < n) (p : 0 < u) (f : Safe P n w)
    (y : Cap w l P.labels (nodes (box A B (arm q) w) w P) H) :
    dist (read l P A B (longer q p) w) (read l P A B (arm q) w)^2 ≤
      H * |price l A B n u w| := by
  have e (j) := f.long q p A B j
  change ∀ j, (nodes (dim (slots (tag n u) w) (A.len w) (B.len w)) w P j 2).val = _ at e
  rw [dist_eq_norm]
  change ‖avg w l P.labels (nodes (dim (slots (tag n u) w) (A.len w) (B.len w)) w P) {base} -
    read l P A B (arm q) w‖^2 ≤ _
  rw [outer_eq] at e ⊢
  refine difference (a:=A.len w) (b:=B.len w) (r:=cut w n) (s:=outer n u w)
    (fun j => ⟨?_,?_,?_⟩) (f.margin (A.len w) (B.len w)) y
  · rfl
  · rfl
  exact (f.top (A.len w) (B.len w) j).trans (e j).symm

variable {E : ℝ}

lemma Holds.extend (g : Room P n) (q : 0 < u)
    (c : Charges l n M K E) (a : between n M A.size) (b : between n M B.size)
    (i : length n ≤ u) (j : length n + u ≤ M*n)
    (h : Holds l P A B (arm g.1) H) (v : 0 ≤ H) :
    Holds l P A B (longer g.1 q) (K*H) ∧
      ∀ᶠ w in BoxControl.fine,
        dist (read l P A B (longer g.1 q) w) (read l P A B (arm g.1) w) ≤ √(H*E) := by
  apply eventually_and.mp
  filter_upwards [g.safe,h,c A B u a b i j] with w f y z
  constructor
  · have e (j) : Together (a:=A.len w) (b:=B.len w) (r:=cut w n) (t:=tag n u w)
        (nodes (box A B (arm g.1) w) w P j) (nodes (box A B (longer g.1 q) w) w P j) :=
      ⟨rfl,rfl,(f.top (A.len w) (B.len w) j).trans (f.long g.1 q A B j).symm⟩
    exact fun T => ((cap_pad (s:=extra u w) rfl e (f.margin (A.len w) (B.len w)) v y) T).trans
      (mul_le_mul_of_nonneg_right z.1 v)
  exact Real.le_sqrt_of_sq_le ((stretch g.1 q f y).trans (mul_le_mul_of_nonneg_left z.2 v))

#print axioms stretch
#print axioms Holds.extend

end YMCS.Marked.InfiniteBox
