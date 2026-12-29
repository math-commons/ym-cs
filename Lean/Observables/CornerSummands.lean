import AxisProduct

/-!
# Translate and reflect mixed clusters before projecting into the stationary space
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Filter
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Corner.Clover
open Torus Torus.Bridge Torus.Rigid
open Chart Half Reversal
open InfiniteBox InfiniteBox.Discrete
variable {N : Shape} {d e o i j : Axis} {x : Chart.Index} {r s n m l : ℕ}
variable {P : Pattern m} {U V : Input} {f g : Input → ℂ}
variable {w : Mesh 1} {L : Axis → ℕ}

variable {I J : Type} [Fintype I] [Fintype J]
variable {α : Type*} {φ : Filter α} {G : α → Mesh 1} {H : ℝ}
variable {B : Batch I} {X : B.Sites}

variable {Y : α → B.Sites} {D : Period} {a : Plan m} {b : Plan n}
open ThermalBound (Scalar)
open Five.Exterior.Counts (Start)

open InfiniteBox.Space InfiniteBox.Multiples
open scoped NNReal InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : CommonTime.Flow E} {ψ : StateWord → E} {R₀ : E →L[ℂ] E →L[ℂ] E}
variable {u v : Period} {T : ℝ}

def liftWord (a : Plan m) : StateWord := if h : Upper a then ⟨m,a,h⟩ else empty
def mirrorPlan (d : Axis) (a : Plan m) : Plan m := ⟨a.labels,negateAxis d ∘ a.pos⟩
def Batch.slide (B : Batch I) (u : Period) : Batch I :=
  ⟨B.width,fun i => InfiniteBox.shift (B.plan i) u,B.coeff⟩
def Batch.back (B : Batch I) (d : Axis) : Batch I :=
  ⟨B.width,fun i => mirrorPlan d (B.plan i),
    fun i => conj (B.coeff i) * signAt d (B.plan i)⟩

def Batch.vector (B : Batch I) (ψ : StateWord → E) :=
  ∑ i, B.coeff i • ψ (liftWord (B.plan i))

def Batch.part (B : Batch I) (F : CommonTime.Flow E) (ψ : StateWord → E) :=
  vacuumPart F (B.vector ψ)

def Batch.Future (B : Batch I) := B.Clean ∧ B.Above 2

omit [Fintype I] in
lemma Batch.Future.upper (h : B.Future) (i : I) : Upper (B.plan i) := ⟨h.1 i,h.2 i⟩

lemma mirror_upper (p : Upper a) (v : d ≠ 2) : Upper (mirrorPlan d a) := by
  refine ⟨(neg_injective d).comp p.1,fun j => ?_⟩
  simpa only [mirrorPlan,Function.comp_apply,negateAxis,if_neg v.symm] using p.2 j

lemma shift_upper (h : Upper a) (p : 0 ≤ u 2) : Upper (InfiniteBox.shift a u) :=
  ⟨fun _ _ e => h.1 (funext fun i => add_right_cancel (congrFun e i)),
    fun i => add_pos_of_pos_of_nonneg (h.2 i) p⟩

omit [Fintype I] in
lemma Batch.Clean.slide (h : B.Clean) (u : Period) : (B.slide u).Clean :=
  fun i _ _ e => h i (funext fun j => add_right_cancel (congrFun e j))

omit [Fintype I] in
lemma Batch.Positive.slide (h : B.Positive) (p : ∀ d, 0 ≤ u d) : (B.slide u).Positive :=
  ⟨h.1.slide u,fun d i j => add_pos_of_pos_of_nonneg (h.2 d i j) (p d)⟩

omit [Fintype I] in
lemma Batch.Future.back (h : B.Future) (v : d ≠ 2) : (B.back d).Future :=
  ⟨fun i => (mirror_upper (h.upper i) v).1,fun i => (mirror_upper (h.upper i) v).2⟩

lemma Batch.part_sum (B : Batch I) (F : CommonTime.Flow E) (ψ : StateWord → E) :
    B.part F ψ = ∑ i, B.coeff i • vacuumPart F (ψ (liftWord (B.plan i))) := by
  simp only [part,vector,map_sum,map_smul]

#print axioms Batch.Future.upper
#print axioms mirror_upper
#print axioms shift_upper
#print axioms Batch.Clean.slide
#print axioms Batch.Positive.slide
#print axioms Batch.Future.back
#print axioms Batch.part_sum

end YMCS.Marked.Corner.Clover
