import OrderedCurl
/-!
# Sparse symmetric matrices for the two marked clovers
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Classical Matrix ContDiff RealInnerProductSpace
namespace YMCS.Torus.ParityClover.Grid.Cube
open YMCS.Curvature.Block
open YMCS.AnalyticHistory.Powers (Face)
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.CloverTail.Moments
open Vacuum Vacuum.Slice ScoreRows.Propagation.VacuumDensity.Mixed
open ScoreRows.Propagation.Assembly.Smoothing.MatrixData
open YMCS.Variation YMCS.Ward
open YMCS.Marked.XJ.Match.Compatible.Carry
variable {m : ℕ+}

open YMCS.CloverTail

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def atom (i j : ι) : Mat ι := Matrix.single i j 1 + Matrix.single j i 1

omit [Fintype ι] in
theorem atom_symm (i j : ι) : (atom i j)ᵀ = atom i j := by
  simp only [atom,Matrix.transpose_add,Matrix.transpose_single,add_comm]

theorem atom_value (a : ι → ℝ) (i j : ι) :
    Moments.quad (atom i j) a = 2 * a i * a j := by
  simp [Moments.quad,atom,dotProduct,Matrix.mulVec,Matrix.single_apply,Finset.sum_add_distrib,
    add_mul,mul_add,ite_and]
  ring

variable {κ : Type}
omit [DecidableEq ι] in
lemma quad_sum (s : Finset κ) (F : κ → Mat ι) (a : ι → ℝ) :
    Moments.quad (∑ i ∈ s, F i) a = ∑ i ∈ s, Moments.quad (F i) a := by
  induction s using Finset.induction_on with
  | empty => simp [Moments.quad]
  | @insert x s hx ih => rw [sum_insert hx,sum_insert hx,quad_add,ih]
end

abbrev Corner := Bool × Bool
def fieldIndex (h : Bool) : Axis := if h then 1 else 0
def orientation (h : Bool) : ℝ := if h then -1 else 1
def label (h : Bool) := if h then shear else diagonal

def leaf (x : Point m) (c : Axis) (h : Bool) (s : Corner) : Ix m :=
  if h then (((back (back x 0 s.2) 2 s.1,0),c),2)
  else (((back (back x 2 s.2) 1 s.1,1),c),2)

theorem leaf_value (x : Point m) (c : Axis) (h : Bool) (a : Dir m) :
    fieldOf (readFlux m a) c x (fieldIndex h) =
      orientation h * (∑ s : Corner, a (leaf x c h s)) / 4 := by
  rw [fieldOf,Fintype.sum_prod_type]
  change (∑ s : Bool, ∑ t : Bool, orient a c _ _ _) / 4 = _
  rw [Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun t _ => ?_
  cases h
  · rw [show orientation false = 1 from rfl,one_mul]
    rfl
  · rw [show orientation true = -1 from rfl,neg_one_mul]
    rfl

def markMatrix (x : Point m) (h : Bool) : Mat (Ix m) :=
  (orientation h / 32) • ∑ c : Axis, ∑ s : Corner, ∑ t : Corner,
    atom (leaf x c false s) (leaf x c h t)

theorem mark_symm (x : Point m) (h : Bool) : (markMatrix x h)ᵀ = markMatrix x h := by
  simp only [markMatrix,Matrix.transpose_smul,Matrix.transpose_sum,atom_symm]

theorem mark_value (x : Point m) (h : Bool) (a : Dir m) :
    Moments.quad (markMatrix x h) a = Clover.tensor x (label h) (readFlux m a) := by
  have f : (label h).val.1 = fieldIndex false := by cases h <;> rfl
  have g : (label h).val.2 = fieldIndex h := by cases h <;> rfl
  simp only [markMatrix,quad_smul,quad_sum,atom_value,Clover.tensor,f,g,leaf_value,
    show orientation false = 1 from rfl,one_mul,Finset.mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [div_mul_div_comm,Finset.sum_mul]
  simp only [Finset.mul_sum,Finset.sum_div]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  ring

theorem mark_form (x : Point m) (h : Bool) :
    Moments.Form ordered (markMatrix x h) (Clover.mark x (label h)) := by
  refine ⟨mark_symm x h,fun z => ?_⟩
  have e : Clover.mark x (label h) 0 = 0 := by
    simp [Clover.mark_eq,Clover.tensor,fieldOf]
  rw [e,sub_zero,mark_value,read_ordered,Clover.mark_eq]

#print axioms mark_value
#print axioms mark_form

end YMCS.Torus.ParityClover.Grid.Cube
end
