import TorusStressFarCube
/-! In an inner box separated from the far end, the excess is nearly nonincreasing in every direction. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

open Real Five.Exterior Five.Exterior.LimitRank Shell.LocalPhase
variable {S : Spectrum D} {r d : ℕ} {C B T R H δ ε K s : ℝ}

structure Inner (S : Spectrum D) (B T C z R δ : ℝ) : Prop extends Leveled S B T C z where
  inner : R ≤ T
  slack : R * (3*C/T) ≤ δ

lemma Inner.inc (h : Inner S B T C z R δ) : Set.Icc B R ⊆ Set.Icc B T :=
  Set.Icc_subset_Icc_right h.inner

lemma Inner.line (h : Inner S B T C z R δ) (a : t ∈ Set.Icc B R)
    (b : x ∈ Set.Icc B R) (c : y ∈ Set.Icc B R) (u : t ≤ s) (i : s ≤ R) :
    LimitRank.excess D z s x y - LimitRank.excess D z t x y ≤ δ := by
  have p := h.positive (h.inc a)
  have w := excess_change (z:=z) S p (h.positive (h.inc b)) (h.positive (h.inc c)) u
  have k := h.positive h.endpt
  exact w.trans ((mul_le_mul_of_nonneg_left (h.rate (h.inc b) (h.inc c))
    (sub_nonneg.mpr u)).trans ((mul_le_mul_of_nonneg_right (by linarith : s-t ≤ R)
      (div_nonneg (mul_nonneg (by norm_num) h.cost) k.le)).trans h.slack))

lemma Inner.high (h : Inner S B T C z R δ) (a : t ∈ Set.Icc B R)
    (b : x ∈ Set.Icc B R) (c : y ∈ Set.Icc B R) :
    LimitRank.excess D z t x y ≤ C + δ := by
  have m := mul_le_mul_of_nonneg_left (h.rate (h.inc b) (h.inc c))
    (h.positive (h.inc a)).le
  have v := mul_le_mul_of_nonneg_right a.2
    (div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) h.cost) (h.positive h.endpt).le)
  linarith only [h.upper (h.inc a) (h.inc b) (h.inc c) z,m,v,h.slack]

end YMCS.Marked.Stress
end
