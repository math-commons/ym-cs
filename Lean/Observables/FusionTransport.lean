import FusionMatch

/-!
# Transport saturation to a different period after removing the cutoff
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

def reflected (l : ℕ) (A : ι → Plan m) (a b c : ℕ) (D : ι → ℝ) (T : Finset Vertex)
    (s : ι × Mesh 1) := reading l (A s.1) a b c (D s.1) T s.2

def Sharp (U : Filter ι) (l : ℕ) (A : ι → Plan m) (a b c : ℕ) (D : ι → ℝ)
    (T : Finset Vertex) :=
  Tendsto (reflected l A a b c D T) (U.curry BoxControl.fine) (𝓝 1)

lemma use_second {α : Type} [TopologicalSpace α] {f : Mesh 1 → α} {x : α}
    (U : Filter ι) (a : Tendsto f BoxControl.fine (𝓝 x)) :
    Tendsto (fun s : ι × Mesh 1 => f s.2) (U.curry BoxControl.fine) (𝓝 x) := by
  exact fun _ h => eventually_curry_iff.mpr (Eventually.of_forall fun _ => a h)

lemma tends_difference {α : Type} {V : Filter α} {x y f g : α → ℝ} {z : ℝ}
    (u : Tendsto x V (𝓝 1)) (v : Tendsto f V (𝓝 1)) (t : Tendsto g V (𝓝 z))
    (h : ∀ᶠ a in V, (y a - x a)^2 ≤ (f a - (x a)^2)*g a) : Tendsto y V (𝓝 1) := by
  have e := (v.sub (u.pow 2)).mul t
  rw [one_pow,sub_self,zero_mul] at e
  have q := (squeeze_zero' (Eventually.of_forall fun i => sq_nonneg (y i - x i)) h e).sqrt
  rw [sqrt_zero] at q
  simp only [sqrt_sq_eq_abs] at q
  have j : Tendsto (fun i => y i - x i) V (𝓝 0) :=
    by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa [Real.norm_eq_abs] using q
  simpa only [sub_add_cancel,zero_add] using j.add u

theorem Sharp.transport (u : Sharp U l A a b c D T) (f : Replicas.Profile l Z₀)
    (t : Front T) (j : 0 < a) (k : 0 < b) (o : 0 < c) (v : c ≤ d)
    (h : ∀ᶠ i in U, Room (A i) c) (r : Sharp U l A a b c D (Board.join T T)) :
    Sharp U l A a b d D T := by
  unfold Sharp at *
  have z := use_second U (BoxControl.price_limit f j k o v).abs
  refine tends_difference u r z (eventually_curry_iff.mpr ?_)
  filter_upwards [h] with i g
  filter_upwards [g.safe,(g.mono v).safe] with w s p
  exact relative_change t o v s p l a b (D i)

lemma Sharp.cycle (h : Sharp U l A a b c D T) :
    Sharp U l (spin ∘ A) b c a D (T.image Board.turn) := by
  unfold Sharp at *
  exact h.congr fun s => by
    simp only [reflected,reading,Function.comp_apply,rotate_obs,
      card_image_of_injective _ turn_inj]

lemma Sharp.square (u : Sharp U l A a b c D T) (h : ∀ᶠ i in U, Room (A i) c)
    (t : Front T) (p : ∀ᶠ s in U.curry BoxControl.fine,
      reflected l A a b c D (Board.join T T) s ≤ 1) :
    Sharp U l A a b c D (Board.join T T) := by
  unfold Sharp at *
  have y := u.pow 2
  rw [one_pow] at y
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' y tendsto_const_nhds ?_ p
  refine eventually_curry_iff.mpr ?_
  filter_upwards [h] with i g
  filter_upwards [g.safe] with w s
  exact relative_square t s l a b (D i)

#print axioms use_second
#print axioms tends_difference
#print axioms Sharp.transport
#print axioms Sharp.cycle
#print axioms Sharp.square

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion
