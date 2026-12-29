import ChainTests

/-!
# Uniform Taylor estimates at a moving terminal anchor
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Slice YMCS.Torus.Vacuum.Slice.Continuation
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.AbsoluteComposition YMCS.SpatialCost YMCS.Evaluation
open YMCS.MeanSeries YMCS.Ward.Path
variable {k : ℤ} {l : ℕ+} {τ : ℝ} {p : Setup l τ k}
variable {α : Type} {m n q : ℕ} {i j : Color}


structure Family (p : Setup l τ k) (α : Type) where
  along : Filter α
  grid : α → Shape
  base : ∀ a, Site (grid a)
  t : α → ℝ
  pos : ∀ a, 0 < t a
  small : ∀ a, t a ≤ 1
  tends : Tendsto t along (𝓝 0)

abbrev Scalars (R : Family p α) := ∀ a, Field (R.grid a) → ℂ
abbrev Blocks (R : Family p α) := ∀ a, Field (R.grid a) → Block
abbrev Spins (R : Family p α) := ∀ a, Field (R.grid a) → SU

def Holds (R : Family p α) (n : ℕ) (f : Scalars R) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in R.along,
    ∃ X : Series (AngleSlot (R.grid a)),
      cost (siteCost p.s₂.r p.s₂.disk.data.pos.le (R.base a)) X ≤ C * R.t a ^ n ∧
        FieldSeries p.t p.c (f a) X

variable {R : Family p α} {f g : Scalars R}

lemma Holds.weaken (x : Holds R n f) (e : m ≤ n) : Holds R m f := by
  obtain ⟨C,c,h⟩ := x
  refine ⟨C,c,?_⟩
  filter_upwards [h] with a t
  obtain ⟨X,b,s⟩ := t
  exact ⟨X,b.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (R.pos a).le (R.small a) e) c.le),s⟩

lemma Holds.add (x : Holds R n f) (y : Holds R n g) : Holds R n (f+g) := by
  obtain ⟨C,c,h⟩ := x
  obtain ⟨D,d,w⟩ := y
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [h,w] with a v u
  obtain ⟨X,b,s⟩ := v
  obtain ⟨Y,e,r⟩ := u
  rw [add_mul]
  refine ⟨X+Y,(addCost ..).trans (add_le_add b e),fun z k t => ?_⟩
  rw [map_add,s z k t,r z k t]
  rfl

lemma Holds.sub (x : Holds R n f) (y : Holds R n g) : Holds R n (f-g) := by
  obtain ⟨C,c,h⟩ := x
  obtain ⟨D,d,w⟩ := y
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [h,w] with a v u
  obtain ⟨X,b,s⟩ := v
  obtain ⟨Y,e,r⟩ := u
  rw [add_mul]
  refine ⟨X-Y,(minus_cost ..).trans (add_le_add b e),fun z k t => ?_⟩
  rw [map_sub,s z k t,r z k t]
  rfl

lemma Holds.mul (x : Holds R n f) (y : Holds R m g) : Holds R (n+m) (f*g) := by
  obtain ⟨C,c,h⟩ := x
  obtain ⟨D,d,w⟩ := y
  refine ⟨C*D,by positivity,?_⟩
  filter_upwards [h,w] with a v u
  obtain ⟨X,b,s⟩ := v
  obtain ⟨Y,e,r⟩ := u
  have t := R.pos a
  rw [pow_add,mul_mul_mul_comm]
  refine ⟨X*Y,?_,fun z k t => ?_⟩
  · exact (RowSubstitution.attach _ _ (Set.mem_singleton _) X Y).trans
      (mul_le_mul b e (SpatialCost.nonneg _ _) (by positivity))
  rw [map_mul,s z k t,r z k t]
  rfl

lemma holds_zero (R : Family p α) (n : ℕ) : Holds R n 0 := by
  refine ⟨1,one_pos,Eventually.of_forall fun a => ⟨0,?_,?_⟩⟩
  · rw [zeroCost]
    have y := R.pos a
    positivity
  intro u b t
  exact map_zero _

def scalar (R : Family p α) (c : ℂ) : Scalars R := fun _ _ => c

lemma holds_scalar (R : Family p α) (c : ℂ) : Holds R 0 (scalar R c) := by
  refine ⟨‖c‖+1,by positivity,Eventually.of_forall fun a =>
    ⟨AbsoluteSeries.atom 0 c,?_,fun u b t => ?_⟩⟩
  · rw [atomCost]
    simp [siteCost,RowSubstitution.w]
  change Evaluation.test _ _ = _
  rw [basis_eval,(unitPoint _ _).zero,one_mul]
  rfl

lemma Holds.congr (x : Holds R n f)
    (e : ∀ᶠ a in R.along, ∀ U, InPatch p U → f a U = g a U) : Holds R n g := by
  obtain ⟨C,c,h⟩ := x
  refine ⟨C,c,?_⟩
  filter_upwards [h,e] with a v t
  obtain ⟨X,b,s⟩ := v
  exact ⟨X,b,fun z m k => (s _ m k).trans (t _ ⟨z,m,rfl⟩)⟩

lemma Holds.point (x : Holds R n f) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in R.along, ∀ U, InPatch p U → ‖f a U‖ ≤ C*R.t a^n := by
  obtain ⟨C,c,h⟩ := x
  refine ⟨C,c,?_⟩
  filter_upwards [h] with a v U t
  obtain ⟨X,b,s⟩ := v
  obtain ⟨u,k,rfl⟩ := t
  rw [← s u k (unit_box (k.trans (chart_small p).le))]
  exact (Evaluation.contract _ _).trans ((boundNorm _ _).trans b)

lemma Holds.scale (x : Holds R n f) (c : ℂ) : Holds R n (scalar R c * f) := by
  simpa only [Nat.zero_add] using (holds_scalar R c).mul x

lemma Holds.neg (x : Holds R n f) : Holds R n (-f) := by
  simpa only [zero_sub] using (holds_zero R n).sub x

lemma holds_sum {ι : Type} {f : ι → Scalars R} (s : Finset ι)
    (h : ∀ i ∈ s, Holds R n (f i)) : Holds R n (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact holds_zero R n
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self ..)).add (ih fun i e => h i (mem_insert_of_mem e))

#print axioms Holds.weaken
#print axioms Holds.add
#print axioms Holds.sub
#print axioms Holds.mul
#print axioms holds_zero
#print axioms holds_scalar
#print axioms Holds.congr
#print axioms Holds.point
#print axioms Holds.scale
#print axioms Holds.neg
#print axioms holds_sum

end YMCS.Marked.XJ.Match.Compatible.LocalLift
