import PureTest
/-!
# Weighted absolute coefficient bounds on the composed physical curl rows
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Pure

open YMCS YMCS.Descent
open Filter Topology Finset Torus Torus.Cells Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows Torus.Vacuum.Slice.ScoreRows.Propagation
open Conversion Assembly Assembly.Inputs Assembly.Moving Assembly.Criterion Assembly.Smoothing.MatrixData
open YMCS.ImplicitRows YMCS.SpatialCost YMCS.RowSubstitution
open scoped Classical
variable {l : ℕ+} {M N : Shape}
    {β τ ρ r a K R D D₀ δ σ b J L₀ t : ℝ}
    {h : 0 < r} {ha : 0 < a}
    {C : Schur.Cov (fine l M)} {F : Torus.Field (fine l M) → ℝ}
    {n : ℕ}



open YMCS.Ward.Path YMCS.AnalyticHistory YMCS.AnalyticHistory.Powers
open YMCS.Descent.First YMCS.Marked.XJ.Match.Compatible
open YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
variable {k : ℤ} {p : Setup l τ k} {μ : ℝ} {B : Branch l M β τ F}
  {X : Site M → ℝ} {U V G : ℝ}

def unitSlot (i : AngleSlot M) : Row M := Pi.single i 1

def fee (p : Setup l τ k) (o : Site M) (φ : Row M → ℝ) :=
  ∑ i : AngleSlot M, |φ (unitSlot i)| * pointCost p o (AnalyticHistory.tail i)

lemma dual (o : Site M) (φ : Row M →ₗ[ℝ] ℝ)
    (h : ∀ v, (∀ i, |v i| ≤ pointCost p o (AnalyticHistory.tail i)) → |φ v| ≤ U) :
    fee p o φ ≤ U := by
  let W := fun i : AngleSlot M => pointCost p o (AnalyticHistory.tail i)
  let y (i : AngleSlot M) := if 0 ≤ φ (unitSlot i) then W i else -W i
  have a : ∀ i, |y i| ≤ W i := by
    intro i
    have b : 0 ≤ W i := (soft_cost p o).positive _ |>.le
    unfold y
    split <;> simp [abs_of_nonneg b]
  have r : ∑ i, y i • unitSlot i = y := by
    ext j
    simp [unitSlot,Pi.single_apply,Finset.sum_apply,mul_ite]
  have q : fee p o φ = φ y := by
    conv_rhs => rw [← r,map_sum]
    refine sum_congr rfl ?_
    intro i _
    rw [map_smul,smul_eq_mul]
    change |φ (unitSlot i)| * W i = y i * φ (unitSlot i)
    unfold y
    split
    · rw [abs_of_nonneg ‹_›,mul_comm]
    · rw [abs_of_neg (lt_of_not_ge ‹_›)]
      ring
  exact (q.trans_le (le_abs_self _)).trans (h y a)

def Follows (l : ℕ+) (τ : ℝ) (n : ℕ) (o : Site N → Site M) (P : Row M →ₗ[ℝ] Row N) :=
  ∀ X v, Chain l τ X v n (X ∘ o) (P v)

def readCurl (P : Row M →ₗ[ℝ] Row N) (x : Face N) : Row M →ₗ[ℝ] ℝ where
  toFun v := diff (P v) x
  map_add' v w := by
    simp only [map_add,diff,YMCS.Ward.Path.curl,Pi.add_apply]
    ring
  map_smul' a v := by
    simp only [map_smul,diff,YMCS.Ward.Path.curl,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

theorem Follows.price {o : Site N → Site M} {P : Row M →ₗ[ℝ] Row N}
    (q : Follows l τ n o P) (f : Family p μ D G)
    (x : Face N) (u : Axis) :
    let U := 2+2*Real.exp 1
    let V := U*(1+Real.exp 1)
    fee p (o (feet x)) (readCurl P x) ≤ (U+2*G*V) / ((l.val:ℝ)^2)^n ∧
    fee p (o (feet x)) (readCurl P (shiftFace u x) - readCurl P x : Row M →ₗ[ℝ] ℝ) ≤
      V / ((l.val:ℝ)^2)^n / 2^n := by
  have m := soft_cost p (o (feet x))
  have a : (pointCost p (o (feet x)) ∘ o) (feet x) = 1 := by simp [pointCost]
  constructor
  · apply dual
    intro v b
    have z := ((q _ v).cost f m b x u).1
    rw [a,mul_one] at z
    exact z
  apply dual
  intro v b
  have z := ((q _ v).cost f m b x u).2
  rw [a,mul_one] at z
  exact z

#print axioms dual
#print axioms Follows.price

end YMCS.Pure
