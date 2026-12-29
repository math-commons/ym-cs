import PairTimeMesh

/-!
# Turn the reflected pair into an early face on each transverse axis
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
open MeasureTheory
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length priceAt)
open ThermalBound (Scalar)
open Five Five.Exterior
open scoped InnerProductSpace ComplexConjugate ComplexOrder
variable {N : Shape} {r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}

variable {F G : Field N → ℂ} {β : ℝ} {k : ℤ}
variable {ι : Type} {U : Filter ι} {A : ι → Plan m} {D : ι → ℝ}

variable {u v : ℝ}

open Free
variable {a b c d : ℕ}
open BoxControl (small quoted)
open LimitRank (Fast pref)
variable {z μ : ℝ} {E : ℕ → ℝ}


variable {q o : ℕ}

def first := mirror.image Board.turn

def second := first.image Board.turn

lemma first_front : Front first := by
  intro v e
  simp only [first,mirror,Board.join,image_union,image_singleton,mem_union,mem_singleton] at e
  rcases e with rfl|rfl <;> rfl

lemma second_front : Front second := by
  intro v e
  simp only [second,first,mirror,Board.join,image_union,image_singleton,mem_union,mem_singleton] at e
  rcases e with rfl|rfl <;> rfl

lemma first_card : first.card = 2 := by
  rw [first,card_image_of_injective _ turn_inj,mirror_size]

lemma second_card : second.card = 2 := by
  rw [second,card_image_of_injective _ turn_inj,first_card]

lemma cross_change (p : Front T) (h : 0 < c) (v : c ≤ d) (g : Safe P c w) (f : Safe P d w)
    (l a b : ℕ) :
    ‖observation l P a b d T w - observation l P a b c T w‖^2 ≤
      ‖observation l P a b c (Board.join T T) w‖ * |quoted l a b c d w| := by
  have e (j) := f.top a b j
  unfold observation dim3
  unfold dim3 at e
  rw [← BoxControl.half_eq w h v] at e ⊢
  have y (j) : LengthChange.Match (a:=full w a) (b:=full w b) (r:=cut w c)
      (s:=cut w (2*d-c)) (nodes (dim3 w a b c) w P j)
      (nodes (dim (side (cut w c) (cut w (2*d-c))) (full w a) (full w b)) w P j) :=
    ⟨rfl,rfl,(g.top a b j).trans (e j).symm⟩
  exact (change_variance y (g.margin a b) p w l P.labels).trans
    (mul_le_mul_of_nonneg_right (sub_le_self _ (sq_nonneg _)) (abs_nonneg _))

#print axioms first_front
#print axioms second_front
#print axioms first_card
#print axioms second_card
#print axioms cross_change

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
