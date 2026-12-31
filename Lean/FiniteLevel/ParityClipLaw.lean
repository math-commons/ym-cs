import ParityThirdLaw
import JetClipRead
import BallExpectation
/-!
# Removing the unused tags from the conditioned high Gaussian

Clipping the real high coordinates is the identity almost surely.
The resulting law is still the normalized product of the restricted
Gaussian factors, with the original cutoff.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Classical
namespace YMCS.Torus.ParityClover.Bare
open Vacuum Vacuum.Slice Cells
open YMCS.Curvature.Jet YMCS.Vertices

variable {l : ℕ+} {M : Shape} (P : Parameters)
abbrev Tagged (l : ℕ+) (M : Shape) := Free l M ⊕ Fin 2 → Colour.Triple

variable {n : ℕ}
abbrev WithTags (l : ℕ+) (M : Shape) (n : ℕ) := Free l M ⊕ Fin n → Colour.Triple

lemma clip_ae :
    ∀ᵐ Z : WithTags l M n ∂gaussian (Free l M ⊕ Fin n) P,
      BoundMarks.highClip P Z = fun i => Z (.inl i) := by
  have r := div_pos (P.tp.trans_le P.td) P.tp
  let ν := Conditioned.law (volume : Measure Colour.Triple) (P.δ/P.t)
  letI : IsProbabilityMeasure ν := Conditioned.prob _ r
  have a : ∀ᵐ Z : WithTags l M n ∂gaussian (Free l M ⊕ Fin n) P,
      ∀ i : Free l M, ‖Z (.inl i)‖ ≤ P.δ/P.t := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : Free l M ⊕ Fin n => ν)
      (.inl i)).quasiMeasurePreserving.ae (law_ae volume _)
  filter_upwards [a] with Z h
  exact funext fun i => if_pos (h i)

theorem clip_integral (f : Modes l M → ℝ) :
    (∫ Z : WithTags l M n, f (BoundMarks.highClip P Z) ∂gaussian (Free l M ⊕ Fin n) P) =
      ∫ X, f X ∂gaussian (Free l M) P := by
  have r := div_pos (P.tp.trans_le P.td) P.tp
  let ν := Conditioned.law (volume : Measure Colour.Triple) (P.δ/P.t)
  letI : IsProbabilityMeasure ν := Conditioned.prob _ r
  have h := measurePreserving_sumPiEquivProdPi (X:=fun _ : Free l M ⊕ Fin n => Colour.Triple)
    (fun _ => ν)
  have t := h.integral_comp' (fun z => f z.1)
  rw [integral_fun_fst,probReal_univ,one_smul] at t
  refine Eq.trans (integral_congr_ae ?_) t
  filter_upwards [clip_ae (n:=n) (l:=l) (M:=M) P] with Z a
  exact congrArg f a

theorem clip_third (a f g : Modes l M → ℝ) :
    Response.third (gaussian (Free l M ⊕ Fin n) P)
      (fun Z => a (BoundMarks.highClip P Z))
      (fun Z => f (BoundMarks.highClip P Z))
      (fun Z => g (BoundMarks.highClip P Z)) =
      Response.third (gaussian (Free l M) P) a f g := by
  simp only [Response.third,Response.cov,clip_integral (n:=n) P (fun X => a X * (f X * g X)),
    clip_integral (n:=n) P (fun X => f X * g X),clip_integral (n:=n) P (fun X => a X * f X),
    clip_integral (n:=n) P (fun X => a X * g X),clip_integral]

#print axioms clip_ae
#print axioms clip_integral
#print axioms clip_third
end YMCS.Torus.ParityClover.Bare
end
