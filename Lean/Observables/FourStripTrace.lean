import FourStripCentered

/-!
# A trace inequality for every stationary clover Gram matrix
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.FourStrip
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
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {sites : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open Space
open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {ι : Type} [Fintype ι] {x y : StateWord}

open CrossTrace (Grid Tests Probe Cross earlyPart latePart duo prob)
variable {u v w₀ : ℕ} {β : ℝ}
variable {W Z : Fin m → StateWord} {M : Grid m}

variable [CompleteSpace E]

theorem finite_width (f : Replicas.Profile l F₀) (a : Fast (Stress.rect F₀) z d (pref d) μ)
    (b : 0 < d) (v : 0 < μ) (g : Theory l A φ) (k : 0 < c)
    (h : ∀ i, Short c (W i)) (M : Grid m) :
    (massRead M (projected A φ W))^2 ≤
      d * CrossTrace.matchSum (simple M (front l W)) (simple M (back l c W)) := by
  have p : Scalar l d := ⟨_,_,_,_,f,b,le_rfl,v,a⟩
  obtain ⟨D,t,e⟩ := stationary f a b v g k h M
  have w := lower p g k h M e
  unfold Test CrossTrace.Cross at t
  linarith only [w,t]

lemma compress {V : ℕ → Grid m} {Z : Grid m} (M : Grid m) (h : CrossTrace.Tracks atTop V Z) :
    CrossTrace.Tracks atTop (fun n => simple M (V n)) (simple M Z) :=
  fun _ _ => contract_limit _ _ h

theorem trace_bound (f : Replicas.Profile l F₀) (a : Fast (Stress.rect F₀) z d (pref d) μ)
    (b : 0 < d) (v : 0 < μ) (g : Theory l A φ)
    (W : Fin m → StateWord) (M : Grid m) :
    (massRead M (projected A φ W))^2 ≤
      d * CrossTrace.matchSum (simple M (projected A φ W)) (simple M (projected A φ W)) := by
  have p : Scalar l d := ⟨_,_,_,_,f,b,le_rfl,v,a⟩
  have t := (compress M (centered_front p g W)).pairs (compress M (centered_back p g W))
  refine ge_of_tendsto (t.const_mul (d:ℝ)) ?_
  filter_upwards [centered_short W,eventually_gt_atTop 0] with n h k
  have e := finite_width f a b v g (show 0 < 6*n by positivity) h M
  rw [centered_projected g] at e
  exact e

#print axioms finite_width
#print axioms compress
#print axioms trace_bound

end YMCS.Marked.InfiniteBox.FourStrip
