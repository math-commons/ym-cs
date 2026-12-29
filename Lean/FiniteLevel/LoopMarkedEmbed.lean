import LoopMarkedTaylor
import ActualSource

/-!
# The actual two-field interaction with extra external source coordinates
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

open Cells Slice Slice.Continuation YMCS.Ward.Path
open YMCS.Occurrence
variable {l : ℕ+} {M : Shape} {I J : Type} {m H σ : ℝ}
    (s : Scale l m H) (p : I → Point (fine l M) 1)
    (G : TwoFields.Source l M I)
    {q : J → Scaled l M} (e : I ↪ J) (u : ∀ i, q (e i) = TwoFields.whereAt p i)
    (c : σ ≤ rateOut s)

def ordinary (e : I ↪ J) (u : ∀ i, q (e i) = TwoFields.whereAt p i)
    (c : σ ≤ rateOut s) : Ribbon (TwoFields.input s p G) (Slice.anchor l M) q σ where
  low a := Finsupp.embDomain e (TwoFields.external a)
  weight := TwoFields.rebate s p
  D := TwoFields.distanceCost p
  L := TwoFields.footprint p
  nn := TwoFields.nonneg p
  diam := TwoFields.fits p
  pos := TwoFields.keeps_high p
  incl := by
    intro a j hj
    rw [Finsupp.support_embDomain] at hj
    obtain ⟨i,h,rfl⟩ := mem_map.mp hj
    rw [u]
    exact TwoFields.keeps_low p a i h
  paid := by
    intro a
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right c (TwoFields.nonneg p a))) (norm_nonneg _)).trans
      (TwoFields.allowance s p a)

lemma ordinary_eval (x : J → ℂ) :
    (ordinary s p G e u c).eval x =
      TwoFields.factors s p (x ∘ e) := by
  funext a
  simp only [ordinary,Ribbon.eval,TwoFields.factors,TaylorLog.decorate,Occurrence.power,
    Finsupp.prod_embDomain,Function.comp_apply]

variable {ξ : ℝ} {P : Parameters} {β γ : Type}
    {W : Input (Free l M) β Colour.Triple ℂ}
    {U : Input (Free l M) γ Colour.Triple ℂ}
    (B : Ribbon W (Slice.anchor l M) q σ) (C : Ribbon U (Slice.anchor l M) q σ)

def tinted (P : Parameters) (x : J → ℂ) (X : Modes l M) :=
  Complex.exp (source (TwoFields.input s p G) P (TwoFields.factors s p (x ∘ e)) X) *
    Complex.exp (source W P (B.eval x) X)

include c u in
theorem weighted_ordinary [Countable I] [Countable β] [Countable γ]
    [LinearOrder (Free l M)] (hσ : 0 ≤ σ) (o : Scaled l M) (t : ∀ a, o ∈ C.L a)
    (r : TwoFields.Coarse.Ready s ξ P) (b : TwoFields.Anchors s p ξ G)
    (rw : Distributed W P) (ru : Target U P) :
    ∃ T : AbsoluteSeries.A (J →₀ ℕ), SpatialCost.cost (Marked.anchor q hσ o) T ≤
      (1048576*P.t/P.δ)^2 ∧ ∀ x : J → ℂ, ∀ hx : ∀ j, ‖x j‖ ≤ 1,
      partition (P.δ/P.t) (tinted s p G e B P x) ≠ 0 ∧
      Evaluation.test (character x hx) T =
        response (P.δ/P.t) (tinted s p G e B P x) (source U P (C.eval x)) := by
  have a := weighted P (ordinary s p G e u c) B C hσ o t ⟨r.tilt,r.room⟩
    (TwoFields.joint_row s p G b r.toTuning) rw ru
  have key (x : J → ℂ) : base (ordinary s p G e u c) B P x = tinted s p G e B P x := by
    funext X
    rw [base,ordinary_eval]
    rfl
  simpa only [key] using a

#print axioms ordinary_eval
#print axioms weighted_ordinary
end YMCS.Torus.WilsonLoop.Marked
