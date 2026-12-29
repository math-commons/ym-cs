import FusionCorners

/-!
# Two fixed-torus readings control every larger fixed cube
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

lemma successive {g : ι → ℝ} {f : ι × Mesh 1 → ℝ} {x : ℝ}
    (h : ∀ᶠ i in U, Tendsto (fun w => f (i,w)) BoxControl.fine (𝓝 (g i))) :
    Tendsto f (U.curry BoxControl.fine) (𝓝 x) ↔ Tendsto g U (𝓝 x) := by
  haveI := BoxControl.fine_live
  rw [Metric.tendsto_nhds,Metric.tendsto_nhds]
  constructor
  · intro e ε p
    filter_upwards [h,eventually_curry_iff.mp (e _ (half_pos p))] with i v b
    have t := le_of_tendsto (v.dist (tendsto_const_nhds (x:=x)))
      (b.mono fun _ y => le_of_lt y)
    exact t.trans_lt (half_lt_self p)
  intro e ε p
  refine eventually_curry_iff.mpr ?_
  filter_upwards [h,e ε p] with i v b
  exact (v.dist (tendsto_const_nhds (x:=x))).eventually (gt_mem_nhds b)

lemma sharp_view (h : ∀ᶠ i in U, Valid (A i) ∧ Room (A i) n) (D : ι → ℝ) (l : ℕ) :
    Sharp U l A n n n D {base} ↔
      Tendsto (fun i => D i * ‖view l (A i) n n n‖) U (𝓝 1) := by
  refine successive ?_
  filter_upwards [h] with i v
  have q := v.2
  have e := view_limit l (inside v.1 q q q) q.1 q.1 q.1
  exact (e.norm.const_mul (D i)).congr (fun _ => by simp [reflected,reading])

structure Seed (U : Filter ι) (l : ℕ) (A : ι → Plan m) (n : ℕ) (D : ι → ℝ) : Prop where
  ready : ∀ᶠ i in U, Valid (A i) ∧ Room (A i) n ∧ 0 < D i ∧ Full l (A i) n n n (D i)⁻¹
  limit : Sharp U l A n n n D {base}

lemma Seed.rooms (h : Seed U l A n D) : ∀ᶠ i in U, Room (A i) n :=
  h.ready.mono fun _ v => v.2.1

lemma Seed.spin_seed (h : Seed U l A n D) : Seed U l (spin ∘ A) n D := by
  refine ⟨h.ready.mono fun _ v =>
    ⟨v.1.spin_valid,v.2.1.spin_room,v.2.2.1,v.2.2.2.cycle⟩,?_⟩
  have t := h.limit.cycle
  rwa [image_singleton,show Board.turn base = base by rfl] at t

lemma Seed.upper (h : Seed U l A n D) (T : Finset Vertex) :
    ∀ᶠ s in U.curry BoxControl.fine, reflected l A n n n D T s ≤ 1 := by
  refine eventually_curry_iff.mpr ?_
  filter_upwards [h.ready] with i v
  obtain ⟨_,q,p,f⟩ := v
  filter_upwards [f.read q q q (inv_pos.mpr p).le T] with w e
  exact (mul_le_mul_of_nonneg_left e (pow_nonneg p.le T.card)).trans_eq
    (by rw [← mul_pow,mul_inv_cancel₀ p.ne',one_pow])

theorem Seed.board (h : Seed U l A n D) : BoardSharp U l A n n n D (fun _ => True) := by
  intro T e _
  induction e generalizing A with
  | base => exact h.limit
  | spin _ ih =>
    have t := (ih h.spin_seed.spin_seed (fun _ _ => trivial)).cycle
    rwa [show spin ∘ spin ∘ spin ∘ A = A by funext i; exact spin_three _] at t
  | pair _ v ih => exact (ih h (fun _ _ => trivial)).square h.rooms v (h.upper _)

theorem Seed.large (h : Seed U l A n D) (f : Replicas.Profile l Z₀)
    (o : 0 < n) (v : n ≤ d) :
    Tendsto (fun i => D i * ‖view l (A i) d d d‖) U (𝓝 1) := by
  have y := h.ready.mono fun _ k => And.intro k.1 (k.2.1.mono v)
  exact (sharp_view y _ _).mp (h.board.triple f o v h.rooms)

#print axioms successive
#print axioms sharp_view
#print axioms Seed.rooms
#print axioms Seed.spin_seed
#print axioms Seed.upper
#print axioms Seed.board
#print axioms Seed.large

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion
