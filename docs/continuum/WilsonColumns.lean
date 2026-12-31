import CurlSection
/-!
# Columns of the inverse curl and entries of the bare phase
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Classical ComplexConjugate Matrix ContDiff RealInnerProductSpace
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
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Vacuum.Slice.ScoreRows.Propagation.VacuumDensity.Mixed.Infinitesimal
open YMCS.CloverTail
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.PairSum renaming gap → sep

abbrev Single (m : ℕ+) := Vars (cube m)
def pin (x : Point m) (a c : Axis) : Single m := Pi.single ((x,a),c) 1
def along (a c : Axis) (f : Point m → ℝ) : Single m := ∑ x, f x • pin x a c

lemma along_eq (a c : Axis) (f : Point m → ℝ) (x : Point m) (b d : Axis) :
    along a c f ((x,b),d) = if b = a ∧ d = c then f x else 0 := by
  simp [along,pin,Finset.sum_apply,Pi.single_apply,ite_and]

lemma face_basis (x : Point m) (i j c : Axis) (o : i < j)
    (b d : Axis) (z : Point m) (a : Axis) :
    readFlux m (basis (((x,i),c),j)) d z a b =
      (if z=x ∧ a=i ∧ d=c ∧ b=j then 1 else 0) -
        (if z=x ∧ a=j ∧ d=c ∧ b=i then 1 else 0) := by
  change orient (basis _) d z a b = _
  simp only [orient,basis,Pi.single_apply,Prod.mk.injEq,and_assoc]
  simp only [show (z=x ∧ b=i ∧ d=c ∧ a=j) ↔ (z=x ∧ a=j ∧ d=c ∧ b=i) by tauto]
  by_cases h : z=x ∧ a=i ∧ d=c ∧ b=j
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    simp [o,o.ne]
  by_cases p : z=x ∧ a=j ∧ d=c ∧ b=i
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := p
    simp [o,not_lt.mpr o.le,o.ne.symm]
  simp only [if_neg h,if_neg p,neg_zero,ite_self,sub_zero]

lemma lift_column (x : Point m) (i j c : Axis) (o : i < j) :
    linkMap (recover m) (basis (((x,i),c),j)) =
      along i c (Fourier.potential x j) - along j c (Fourier.potential x i) := by
  funext r
  rcases r with ⟨⟨y,a⟩,d⟩
  change (∑ z : Point m, ∑ b : Axis,
    Fourier.potential z b y * readFlux m (basis (((x,i),c),j)) d z a b) = _
  simp only [face_basis x i j c o,Pi.sub_apply,along_eq,mul_sub,sum_sub_distrib]
  simp [ite_and,Finset.sum_ite_irrel]

def bil (X Y : Single m) := D₂ Wilson.odd 0 X Y / 2
def hess (a c b d : Axis) (z : Point m) := bil (pin z a c) (pin 0 b d)

lemma pin_shift (x y : Point m) (a c : Axis) :
    Wilson.translate y (pin x a c) = pin (x-y) a c := by
  funext i
  rcases i with ⟨⟨z,b⟩,d⟩
  change pin x a c ((z+y,b),d) = _
  simp [pin,Pi.single_apply,← eq_sub_iff_add_eq]

lemma hess_diff (x y : Point m) (a c b d : Axis) :
    bil (pin x a c) (pin y b d) = hess a c b d (x-y) := by
  have z := Wilson.transform (Wilson.translate y) 1 (fun u => by rw [Wilson.slide,one_mul])
    (pin x a c) (pin y b d)
  rw [pin_shift,pin_shift,sub_self,one_mul] at z
  exact congrArg (· / 2) z.symm

theorem hess_zero (a c b d : Axis) (m : ℕ+) :
    ∑ z : Point m, hess a c b d z = 0 := by
  have v : ∑ z : Point m, pin z a c =
      Wilson.constant (fun i j => if j=a ∧ i=c then 1 else 0) := by
    funext t
    rcases t with ⟨⟨x,b⟩,d⟩
    simp [pin,Wilson.constant,Finset.sum_apply,Pi.single_apply,ite_and]
  simp only [hess,bil,← Finset.sum_div,← _root_.sum_apply,← map_sum,v]
  rw [Wilson.odd_smooth.isSymmSndFDerivAt_of_omega,Wilson.harmonic,zero_div]

#print axioms lift_column
#print axioms hess_diff
#print axioms hess_zero

end YMCS.Torus.ParityClover.Grid.Cube
end
