import ShellSwap
/-!
# A real-axis bound independent of frequency, location, scale and spatial history
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Mirror.Perturb Halving
namespace Physical
variable {I : Type} {lmt : Filter I} {W U : I → Shape} {b g : I → ℝ} {L H : Period}
variable {t : ℝ} {z : ℂ} {d : ℕ}

namespace EnergyShell
open scoped FourierTransform SchwartzMap
variable {i : Axis} {a h : ℝ} {ψ : 𝓢(ℝ, ℂ)}
def shifted (u h : ℝ) (U : Torus.Field N) := u * (energy U - h)

lemma shifted_cont (N : Shape) (u h : ℝ) :
    Continuous (shifted (N:=N) u h) := by
  have b : Continuous (energy (N:=N)) := by
    simp_rw [show (energy (N:=N)) = fun U => ∑ e, SiteCut.mark true e U from
      funext fun U => (sum_mark U).symm]
    exact continuous_finsetSum _ fun e _ => mark_cont true e
  exact continuous_const.mul (b.sub continuous_const)

theorem wave (d : EvenBox N) (β : ℝ) (k : ℤ) (A : List (Layer N i)) (u h t : ℝ) :
    ‖char β k (Seam.witness A) (shifted u h) t‖ ≤ 1 := by
  let B := Facet.waves (mark (N:=N) true) (mark_cont true) (fun _ _ _ h => Facet.agree_mark h)
    (2*π*t*u)
  have q := B.history d β k A
  have e : char β k (Seam.witness A) (shifted u h) t =
      expectation β k (fun U => Layer.eval A U * B.full U) * oscillate t (-u*h) := by
    rw [char,expectation,expectation,div_mul_eq_mul_div,← integral_mul_const]
    refine congrArg (fun x : ℂ => x / Torus.Z N β k) (integral_congr_ae (ae_of_all _ fun U => ?_))
    have v : B.full U = Complex.exp (↑(2*π*t*u * energy U) * Complex.I) := by
      rw [← sum_mark]
      simp only [B,Facet.Tests.full,Facet.waves,mul_sum,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
    change density β k U * (Layer.eval A U * oscillate t (shifted u h U)) =
      density β k U * (Layer.eval A U * B.full U) * oscillate t (-u*h)
    rw [v,oscillate_eq,oscillate_eq,mul_assoc (density β k U),mul_assoc (Layer.eval A U),← Complex.exp_add,shifted]
    congr 3
    push_cast
    ring
  rw [e,norm_mul,oscillate_norm,mul_one]
  exact q

theorem bounded (d : EvenBox N) (β : ℝ) (k : ℤ) (A : List (Layer N i)) (u h : ℝ)
    (ψ : 𝓢(ℝ, ℂ)) :
    ‖expectation β k (fun U => Layer.eval A U * ψ (shifted u h U))‖ ≤
      ∫ t, ‖weight ψ t‖ := by
  rw [show Layer.eval A = ⇑(Seam.witness A) from rfl,smear _ _ _ (shifted_cont N u h)]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => norm_nonneg _) (weight ψ).integrable.norm (ae_of_all _ fun t => ?_))
  dsimp only
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (wave d β k A u h t)

#print axioms shifted_cont
#print axioms wave
#print axioms bounded
end EnergyShell
end Physical
end YMCS.Marked.FiniteLevel.Flow
