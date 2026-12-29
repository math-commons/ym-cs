import BoxRealStep

/-!
# Comparison with the shorter cube in all three directions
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
variable {E X Y Z : ℝ}

def cost3 (H K E : ℝ) := √(H*E) + √(K*H*E) + √(K*(K*H)*E)

theorem three (g : Room P n) (h : Envelope l P n n n H)
    (v : 0 ≤ H) (k : 0 ≤ K) (c : Charges l n M K E)
    (x : length n ≤ X) (y : length n ≤ Y) (z : length n ≤ Z)
    (a : length n + X ≤ M*n) (b : length n + Y ≤ M*n) (d : length n + Z ≤ M*n) :
    let A := longer g.1 ((BoxControl.positive g.1).trans_le x)
    let B := longer g.1 ((BoxControl.positive g.1).trans_le y)
    let D := longer g.1 ((BoxControl.positive g.1).trans_le z)
    let O := arm g.1
    ∀ᶠ w in BoxControl.fine, dist (read l P A B D w) (read l P O O O w) ≤ cost3 H K E := by
  intro A B D O
  have i := BoxControl.positive g.1
  have e : between n M O.size := ⟨le_rfl,by change length n ≤ _;linarith⟩
  have p : between n M A.size := ⟨le_add_of_nonneg_right (i.trans_le x).le,a⟩
  have q : between n M B.size := ⟨le_add_of_nonneg_right (i.trans_le y).le,b⟩
  have t : Holds l P O O O H := h
  obtain ⟨u₁,j₁⟩ := t.cycle.extend g.spin_room (i.trans_le x) c e e x a v
  obtain ⟨u₂,j₂⟩ := u₁.cycle.extend g.spin_room.spin_room (i.trans_le y) c e p y b (by positivity)
  have u₃ := u₂.cycle
  rw [spin_three] at u₃
  have j₃ := (u₃.extend g (i.trans_le z) c p q z d (by positivity)).2
  filter_upwards [j₁,j₂,j₃] with w f₁ f₂ f₃
  change dist (read l (spin P) O O A w) (read l (spin P) O O O w) ≤ _ at f₁
  change dist (read l (spin (spin P)) O A B w) (read l (spin (spin P)) O A O w) ≤ _ at f₂
  rw [cycle_read,cycle_read] at f₁
  rw [cycle_read,cycle_read,cycle_read,cycle_read] at f₂
  change dist (read l P A B D w) (read l P A B O w) ≤ _ at f₃
  exact (dist_triangle _ (read l P A B O w) _).trans
    ((add_le_add f₃ ((dist_triangle _ (read l P A O O w) _).trans
      (add_le_add f₂ f₁))).trans_eq (by unfold cost3;ring))


def Range (n : ℕ) (M : ℝ) (L : Period) :=
  ∀ i, 2*length n ≤ L i ∧ L i ≤ M*n

lemma Range.inside (s : Range n M L) (g : Room P n) (h : Valid P) : Inside P L := by
  have u := BoxControl.positive g.1
  refine ⟨fun i => by linarith [(s i).1],h.1,fun j i => ⟨h.2 j i,?_⟩⟩
  have y := (s i).1
  unfold BoxControl.length at y u
  linarith [(g.2 j i).2]

theorem to_cube (g : Room P n) (h : Envelope l P n n n H)
    (v : 0 ≤ H) (k : 0 ≤ K) (c : Charges l n M K E)
    (j : Valid P) (s : Range n M L) :
    dist (physical l P L) (view l P n n n) ≤ cost3 H K E := by
  haveI := BoxControl.fine_live
  let u (i) := L i - length n
  have x (i) : length n ≤ u i := by unfold u;linarith [(s i).1]
  have y (i) : length n + u i ≤ M*n := by unfold u;linarith [(s i).2]
  let R (i) := longer g.1 ((BoxControl.positive g.1).trans_le (x i))
  have z : rect_size (R 2) (R 0) (R 1) = L := by
    have f (i) : (R i).size = L i := by change length n + (L i - length n) = _;ring
    funext i
    fin_cases i
    · exact f 0
    · exact f 1
    exact f 2
  have t := s.inside g j
  rw [← z] at t ⊢
  exact le_of_tendsto ((read_limit l t).dist
    (view_limit l (inside j g g g) g.1 g.1 g.1))
    (three g h v k c (x 0) (x 1) (x 2) (y 0) (y 1) (y 2))

#print axioms three
#print axioms Range.inside
#print axioms to_cube

end YMCS.Marked.InfiniteBox
