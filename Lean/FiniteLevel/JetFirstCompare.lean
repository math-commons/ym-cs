import JetFirstLadder
/-!
# Separating the unrestricted conditional product, centered field and scalar
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {k : ℤ} {p : Setup l τ k}
    {M N : Shape} {β F a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
open Cluster
variable {r : Rule p} {X : Locations 2} {z R ρ m T γ ξ G C : ℝ}
  {I J : Laws M} {W : Laws N} {j n : ℕ} {s : Sample} {initial : Frame r X z → Prop}

open PairStep.Inherited

lemma add_probe (I : Laws M) (u : Bounded f) (v : Bounded g) :
    I.normalizedProbe (fun X => f X + g X) = I.normalizedProbe f + I.normalizedProbe g := by
  unfold Laws.normalizedProbe Laws.probe
  simp only [add_mul]
  rw [integral_add (integrated I u) (integrated I v),add_div]

namespace Opening
variable (o : Opening r X z ρ m s initial F)

lemma split :
    o.w.whole.normalizedProbe o.e.observable = o.connected + o.product :=
  add_probe o.w.whole o.e.valid.1
    (YMCS.MarkedIntegral.product (o.e.regular 0).1 (o.e.regular 1).1)

theorem compare (hm : 0 ≤ m) (small : z ≤ 1) :
    ‖s.read - (o.connected + o.product) - o.direct‖ ≤
      5*(r.U ρ m * F^8)*exp (-(exponent l ρ*F)) := by
  obtain ⟨V,a,b,c,d,e,_⟩ := o.w.assemble o.d o.e o.step hm
    (o.back _ o.w.hz le_rfl) o.front
  have t := V.compare
  unfold PairStep.Inherited.incoming PairStep.Inherited.Transport.exit at t
  rw [a,b,c,d,e,o.w.input_eq] at t
  have q : s.read = o.w.I.normalizedProbe o.d.observable := congrArg Sample.read o.sample.symm
  rw [q,← o.split]
  conv_rhs => rw [← o.output]
  exact t.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (r.cap_all o.w.hz.le small (r.threshold_one.trans o.w.floor))
    (by norm_num)) (exp_pos _).le)

theorem scalar_bound (n : ℕ) (h : r.bond z F ≤ r.leaf (shrink z F n) F) :
    ‖o.direct‖ ≤ 2*r.D * (z^3 / F^(3*n+2)) := by
  rw [← o.output] at h
  conv_rhs => rw [← o.output]
  refine (o.w.increment_bound o.d).trans (h.trans ?_)
  rw [Rule.leaf,shrink_units o.w.fp]
  have hd := r.size
  have u := o.w.hz
  have f := o.w.fp
  exact (mul_le_mul_of_nonneg_left (r.mult_bounds o.w.floor).2 (by positivity)).trans_eq (by ring)

#print axioms split
#print axioms compare
#print axioms scalar_bound
end Opening
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
