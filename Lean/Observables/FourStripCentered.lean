import FourStripLower
import InertiaWeights

/-!
# Sending the two empty collars to infinity around each word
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

def centered (W : Fin m → StateWord) (n : ℕ) (i : Fin m) := advance (W i) n

lemma centered_short (W : Fin m → StateWord) :
    ∀ᶠ n in atTop, ∀ i, Short (6*n) (centered W n i) := by
  refine eventually_all.mpr fun i => ?_
  obtain ⟨B,v⟩ := fits_exists (W i).upper
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop B)]
    with n h
  intro j
  change (W i).data.pos j 2 + clock (↑(n:ℝ≥0):ℝ) 2 < _
  simp only [clock,if_true,NNReal.coe_natCast,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [h,(abs_lt.mp (v.2.2 j 2)).2]

lemma back_eq (l : ℕ) (W : Fin m → StateWord) (n : ℕ) (i j : Fin m)
    (h : ∀ i, Short (6*n) (centered W n i)) :
    back l (6*n) (centered W n) i j =
    sign (W j).data * Space.corr l (W i).data (Space.reflect (W j).data) (clock (-(2*(n:ℝ)))) := by
  have a := plane_translate l (past (h i) (h j)) (clock (-(n:ℝ)))
  simp only [centered,advance,move_add,NNReal.coe_natCast,Nat.cast_mul,Nat.cast_ofNat] at a
  rw [balance,show (n:ℝ)+ -(6*n/3)+ -n = -(2*n) by ring,
    show (n:ℝ)+ -(6*n/3)- -n = 0 by ring,move_zero] at a
  simp only [back,InfiniteBox.gram,centered,advance,move_add,NNReal.coe_natCast,Nat.cast_mul,
    Nat.cast_ofNat]
  exact congrArg (sign (W j).data * ·) a

lemma negative (v : 0 < μ) {f : Period → ℂ} {z : ℂ} (b : UniformTail μ f z) :
    Tendsto (fun n : ℕ => f (clock (-(2*(n:ℝ))))) atTop (𝓝 z) := by
  obtain ⟨B,C,_,_,e⟩ := b
  have t : Tendsto (fun n : ℕ => 2*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ((Cylinder.exp_fades v C).comp t)
  filter_upwards [t.eventually (eventually_ge_atTop B)] with n p
  have q : clock (-(2*(n:ℝ))) = -clock (2*(n:ℝ)) := by
    funext i
    by_cases h : i=2 <;> simp [clock,h]
  have a : ‖clock (-(2*(n:ℝ)))‖ = 2*n := by rw [q,norm_neg,clock_norm _ (by positivity)]
  simpa only [a,Function.comp_apply] using e (clock (-(2*(n:ℝ)))) (by rwa [a])

variable [CompleteSpace E]

lemma centered_projected (g : Theory l A φ) (W : Fin m → StateWord) (n : ℕ) :
    projected A φ (centered W n) = projected A φ W := by
  funext i j
  simp only [projected,centered,← g.shifts.2,Inertia.proj_time]

lemma centered_front (p : Scalar l r) (g : Theory l A φ) (W : Fin m → StateWord) :
    CrossTrace.Tracks atTop (fun n => front l (centered W n)) (projected A φ W) := by
  intro i j
  refine ((Crossing.horizontal p g (φ (W j))).inner (Crossing.horizontal p g (φ (W i)))
    (𝕜:=ℂ)).congr fun n => ?_
  rw [g.shifts.2,g.shifts.2,g.products.inner]
  rfl

lemma centered_back (p : Scalar l r) (g : Theory l A φ) (W : Fin m → StateWord) :
    CrossTrace.Tracks atTop (fun n => back l (6*n) (centered W n)) (projected A φ W) := by
  intro i j
  obtain ⟨U,a⟩ := Space.action g.products
  obtain ⟨_,_,v,q⟩ := scalar_gap p
  obtain ⟨z,b⟩ := Space.uniform p a g v (q g) (W i).upper.1 (reflect_inj (W j).upper.1)
  have f := (negative v b).const_mul (sign (W j).data)
  rw [Space.identify g v (q g) _ _ b,Doubling.vacuum_left] at f
  exact f.congr' ((centered_short W).mono fun n h => (back_eq l W n i j h).symm)

#print axioms centered_short
#print axioms back_eq
#print axioms negative
#print axioms centered_projected
#print axioms centered_front
#print axioms centered_back

end YMCS.Marked.InfiniteBox.FourStrip
