import LoopMarkedPulse

/-!
# Isotropic cross response from a cyclic turn and the half turns
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball
open YMCS.Triple YMCS.Torus.Vacuum
variable {r : ℝ} (hr : 0 < r)
variable {ι : Type} [Fintype ι]

def Equivariant (W : Rows ι) : Prop :=
  ∀ (g : SU), ((∃ a, g = halfturn a) ∨ g = wheel) →
    ∀ i a, angle W (act g (pulse i a)) = Colour.adjoint g (angle W (pulse i a))

def scalar (W : Rows ι) (i : ι) : ℝ := W 0 (i,0)

lemma Equivariant.diagonal {W : Rows ι} (e : Equivariant W)
    (i : ι) (a : Axis) : angle W (pulse i a) = W a (i,a) • unit a := by
  have k := e (halfturn a) (Or.inl ⟨a,rfl⟩) i a
  rw [halfturn_fixed] at k
  ext b
  by_cases h : b=a
  · subst b
    simp [angle_pulse,unit]
  have q := congrArg (fun x : T => x b) k
  dsimp only at q
  rw [halfturn_coord,if_neg h] at q
  rw [show angle W (pulse i a) b = 0 by linarith]
  simp [unit,Ne.symm h]

lemma Equivariant.shift {W : Rows ι} (e : Equivariant W)
    (i : ι) (a : Axis) : W (a+1) (i,a+1) = W a (i,a) := by
  have k := e wheel (Or.inr rfl) i a
  rw [wheel_next,e.diagonal i a,map_smul,cycle_generator] at k
  rw [← angle_pulse W i (a+1) (a+1),k]
  simp [unit]

lemma Equivariant.identity {W : Rows ι} (e : Equivariant W)
    (i : ι) (a b : Axis) : W b (i,a) = if a=b then scalar W i else 0 := by
  have l : W a (i,a) = scalar W i := by
    fin_cases a
    · rfl
    · exact e.shift i 0
    · exact (e.shift i 1).trans (e.shift i 0)
  rw [← angle_pulse W i a b,e.diagonal,l]
  simp [unit]

theorem equivariant_gram {W V : Rows ι} (e : Equivariant W) (f : Equivariant V) :
    Isotropic W V (∑ i, scalar W i * scalar V i) := by
  intro a b
  rw [gram,Fintype.sum_prod_type]
  by_cases h : a=b
  · subst b
    simp [e.identity,f.identity]
  simp [e.identity,f.identity,h,Ne.symm h]

#print axioms Equivariant.diagonal
#print axioms Equivariant.shift
#print axioms Equivariant.identity
#print axioms equivariant_gram
end YMCS.Torus.WilsonLoop.Marked.Ball

