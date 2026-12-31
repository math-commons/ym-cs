import ParityMovingNormalized
import ParityClipLaw
/-!
# Pulling a dominated limit back through the clipped Gaussian coordinates
-/
set_option autoImplicit false
noncomputable section
open Filter MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.ParityClover.Bare
open Vacuum Vacuum.Slice Cells
open YMCS.Curvature.Jet YMCS.Vertices
variable {l : ℕ+} {M : Shape} (P : Parameters)
    {f : ℝ → Modes l M → ℂ} {x : Modes l M → ℂ}

theorem clip_limit (a : MarkLimit (gaussian (Free l M) P) f x) :
    MarkLimit (gaussian (Free l M ⊕ Fin 2) P)
      (fun t Z => f t (BoundMarks.highClip P Z)) (fun Z => x (BoundMarks.highClip P Z)) := by
  let μ := gaussian (Free l M ⊕ Fin 2) P
  have r := div_pos (P.tp.trans_le P.td) P.tp
  let ν := Conditioned.law (volume : Measure Colour.Triple) (P.δ/P.t)
  letI : IsProbabilityMeasure ν := Conditioned.prob _ r
  have h := measurePreserving_sumPiEquivProdPi (X:=fun _ : Free l M ⊕ Fin 2 => Colour.Triple)
    (fun _ => ν)
  have b : Measure.QuasiMeasurePreserving (fun Z : Tagged l M => fun j => Z (.inl j))
      μ (gaussian (Free l M) P) :=
    (measurePreserving_fst.comp h).quasiMeasurePreserving
  have e := clip_ae (n:=2) (l:=l) (M:=M) P
  obtain ⟨C,c⟩ := a.bounded
  refine ⟨?_,⟨C,?_⟩,?_⟩
  · filter_upwards [a.measurable] with t p
    refine (p.comp_quasiMeasurePreserving b).congr ?_
    filter_upwards [e] with Z d using congrArg (f t) d.symm
  · filter_upwards [c] with t p
    filter_upwards [e,b.ae p] with Z d u
    rw [d]
    exact u
  filter_upwards [e,b.ae a.converges] with Z d u
  simp only [d]
  exact u

#print axioms clip_limit
end YMCS.Torus.ParityClover.Bare
end
