import FusionPlane

/-!
# The complex leading coefficient is unchanged by one extension
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion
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
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}

variable {F G : Field N → ℂ} {β : ℝ} {k : ℤ}
variable {ι : Type} {U : Filter ι} {A : ι → Plan m} {D : ι → ℝ}

def value (l : ℕ) (A : ι → Plan m) (a b c : ℕ) (D : ι → ℝ) (s : ι × Mesh 1) :=
  (D s.1 : ℂ) * observation l (A s.1) a b c {base} s.2

lemma scaled_change (h : 0 < c) (v : c ≤ d) (g : Safe P c w) (f : Safe P d w)
    (l a b : ℕ) (H : ℝ) :
    ‖(H:ℂ)*observation l P a b d {base} w - (H:ℂ)*observation l P a b c {base} w‖^2 ≤
      (reading l P a b c H (Board.join {base} {base}) w - (reading l P a b c H {base} w)^2) *
        |BoxControl.quoted l a b c d w| := by
  have i := slice_change base_front h v g f l a b
  unfold reading
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
    twice_card base_front,pow_mul,card_singleton,pow_one,mul_pow,
    ← mul_sub,mul_assoc]
  exact mul_le_mul_of_nonneg_left i (sq_nonneg _)

variable {B E : Vertex → Prop} {z : ℂ}

structure Phased (U : Filter ι) (l : ℕ) (A : ι → Plan m) (a b c : ℕ) (D : ι → ℝ)
    (B : Vertex → Prop) (z : ℂ) : Prop where
  board : BoardSharp U l A a b c D B
  limit : Tendsto (value l A a b c D) (U.curry BoxControl.fine) (𝓝 z)

lemma Phased.move (h : Phased U l A a b c D B z) (f : Replicas.Profile l Z₀)
    (i : 0 < a) (j : 0 < b) (o : 0 < c) (v : c ≤ d) (r : ∀ᶠ s in U, Room (A s) c)
    (y : B base) (t : B (Board.flip 2 base)) :
    Tendsto (value l A a b d D) (U.curry BoxControl.fine) (𝓝 z) := by
  have m := h.board _ Corner.base (by simpa using y)
  have n := h.board _ (Corner.base.pair base_front) (by simpa [Board.join] using And.intro y t)
  unfold Sharp at m n
  have price := use_second U (BoxControl.price_limit f i j o v).abs
  have u := (n.sub (m.pow 2)).mul price
  rw [one_pow,sub_self,zero_mul] at u
  let Q := fun s => value l A a b d D s - value l A a b c D s
  have q : Tendsto (fun s => ‖Q s‖^2) (U.curry BoxControl.fine) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) (eventually_curry_iff.mpr ?_) u
    filter_upwards [r] with k g
    filter_upwards [g.safe,(g.mono v).safe] with w s p
    exact scaled_change o v s p l a b (D k)
  have e : Tendsto Q (U.curry BoxControl.fine) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [sqrt_sq (norm_nonneg _)] using q.sqrt
  simpa only [Q,sub_add_cancel,zero_add] using e.add h.limit

theorem Phased.step (h : Phased U l A a b c D B z) (f : Replicas.Profile l Z₀)
    (i : 0 < a) (j : 0 < b) (o : 0 < c) (v : c ≤ d) (r : ∀ᶠ s in U, Room (A s) c)
    (e : ∀ v, E (Board.turn v) → v 2 = false ∧ B v ∧ B (Board.flip 2 v))
    (t : E base) : Phased U l (spin ∘ A) b d a D E z := by
  have bb := e base t
  refine ⟨h.board.step f i j o v r e,(h.move f i j o v r bb.2.1 bb.2.2).congr ?_⟩
  intro s
  have m := rotate_obs l (A s.1) a b d {base} s.2
  rw [image_singleton,show Board.turn base = base by rfl] at m
  exact congrArg ((D s.1 : ℂ)*·) m.symm

#print axioms scaled_change
#print axioms Phased.move
#print axioms Phased.step

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion
