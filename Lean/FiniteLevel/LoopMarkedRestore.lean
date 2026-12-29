import LoopMarkedDisplaced

/-!
# Restoring the stationary exponential inside the true tilted integral
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

open Cells Slice Slice.Continuation YMCS.Ward.Path
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.RowSubstitution YMCS.AbsoluteComposition
variable {l : ℕ+} {M : Shape} {n : ℕ} {J K : Type} {m H σ τ β₀ t b ε δ ξ : ℝ}
    {D : Field (fine l M) → ℝ} {G : Field (fine l M) → ℂ}
    {s : Scale l m H} {E : Branch l M β₀ τ D}
    (p : J → Point (fine l M) 1) (e : AngleSlot M ↪ J)
    (u : ∀ i, p (e i) = TwoFields.corners l M i)
    (c : σ ≤ rateOut s) (hσ : 0 ≤ σ)
    (a : K → Point (fine l M) 1)
    (S T : K → TwoFields.Mixed l M J)
    (F : Fin n → Series K) (q : Fin n → Site (fine l M))
    (R : Series K) (o : Site (fine l M))
open YMCS.Evaluation YMCS.Occurrence
variable {I : Type} (A : I → Set J) (B : I → Set K)
    (z : ∀ i j, e j ∉ A i)

open YMCS.MeanSeries
open ScoreRows.Propagation.Assembly.Moving Comparison
open scoped YMCS.AbsoluteSeries
variable {U : Type} (L : JointLift l M)
    (R₁ : Series (AngleSlot (fine l M) ⊕ U)) (Z : Series (AngleSlot M ⊕ U))
    (v : AngleSlot M → ℝ) (T₁ : CoreForm E t v)

variable (r : ReadsLift s E t b ε δ L) (hv : ‖v‖ ≤ b)
    (h : Whole (includeLow _ _) (tagged L U) R₁ s E t b ε δ G Z)
    (a₀ : 0 < δ/ε)

def packed (s : Scale l m H) (ε : ℝ) :=
  seriesAt Z (rc v) * seriesAt R₁ (angleAt L v s ε 0)

lemma angular_rest (x : U → ℂ) :
    rowAt (tagged L U) 0 (Sum.elim (rc v) x) =
    Sum.elim (angleAt L v s ε 0) x := by
  have g := angular_tag (s:=s) (ε:=ε) L v 0 x
  have e : highArgument (scaleHigh s) ε (0:Modes l M) = 0 := by
    ext i; simp [highArgument]
  rw [e] at g
  exact g

def current (L : JointLift l M) (x : U → ℂ) (hx : disk x) (r : ReadsLift s E t b ε δ L)
    (hv : ‖v‖ ≤ b) : Here E (includeLow (AngleSlot M) U) t b where
  x := Sum.elim (rc v) x
  unit := by
    rintro (i|i)
    · exact rc_unit (unit_box (hv.trans r.room.le)) i
    exact hx i
  v := v
  small := hv
  matchAt _ := rfl
  form := T₁

include h hv r in
lemma density_integrable : Integrable (signedPacket T₁ G ε (δ/ε)) (cubeLaw l M ε δ) := by
  have z := (h.2 (current v T₁ L 0 (by intro; simp) r hv)).1
  by_contra bad
  exact z (integral_undef bad)

include h hv r a₀ in
lemma packed_ev (x : U → ℂ) (hx : disk x) :
    ev x (packed L R₁ Z v s ε) =
      ∫ X, chartLaw v T₁ G ε δ X *
        Complex.exp (ev (Sum.elim (angleAt L v s ε X) x) R₁) ∂cubeLaw l M ε δ := by
  let j := current v T₁ L x hx r hv
  have m : Complex.exp (ev (Sum.elim (rc v) x) Z) =
      markMass (includeLow _ _) (tagged L U) R₁ s G ε δ j /
      partition (δ/ε) (signedPacket T₁ G ε (δ/ε)) := (h.2 j).2.2
  have p := rc_unit (unit_box (hv.trans r.room.le))
  have q := angular_unit L v T₁ r hv 0 (Gibbs.origin _ a₀.le)
  have y : ev x (packed L R₁ Z v s ε) =
      ev x (seriesAt Z (rc v)) * ev x (seriesAt R₁ (angleAt L v s ε 0)) :=
    map_mul (evaluate (character x hx)) _ _
  rw [y,series_ev _ p hx,series_ev _ q hx,m,div_mul_eq_mul_div]
  unfold markMass partition chartLaw TiltProduct.law cubeLaw
  simp only [div_mul_eq_mul_div]
  rw [← integral_mul_const,integral_div]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun X => ?_
  change signedPacket T₁ _ _ _ X *
    Complex.exp (increment (tagged L U) (highArgument (scaleHigh s) ε X) (Sum.elim (rc v) x) R₁) *
    _ = _
  rw [increment,angular_tag,angular_rest (s:=s) (ε:=ε),mul_assoc,← Complex.exp_add,sub_add_cancel]

#print axioms angular_rest
#print axioms density_integrable
#print axioms packed_ev
end YMCS.Torus.WilsonLoop.Marked
