import PhysicalTransform
/-!
# The exact exponential transform of the centered intensive energy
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

def centeredEnergy (k : ℤ) (β : ℝ) (U : Torus.Field N) :=
  β / V N * (energy U - energySum k N β)

def source (k : ℤ) (β : ℝ) (U : Torus.Field N) : ℂ := centeredEnergy k β U

lemma center_cont (N : Shape) (k : ℤ) (β : ℝ) :
    Continuous (centeredEnergy (N:=N) k β) := by
  have a : Continuous (energy (N:=N)) := by
    simp_rw [show (energy (N:=N)) = fun U => ∑ e, SiteCut.mark true e U from
      funext fun U => (sum_mark U).symm]
    exact continuous_finsetSum _ fun e _ => mark_cont true e
  exact continuous_const.mul (a.sub continuous_const)

lemma source_cont (N : Shape) (k : ℤ) (β : ℝ) :
    Continuous (source (N:=N) k β) := Complex.continuous_ofReal.comp (center_cont _ _ _)

theorem generated (N : Shape) (k : ℤ) (q : 0 < β) (z : ℂ) :
    generating k β (source (N:=N) k β) 0 z = centered N k β (z * ↑(β / V N)) := by
  rw [Halving.centered,← Mirror.Perturb.division,Mirror.Perturb.ratio,Mirror.Perturb.reading,
    Torus.WilsonLoop.Time.Ribbon.pairing_apply,expectation,real_mean N k q,generating,
    MarkedIntegral.response,div_mul_eq_mul_div,← integral_mul_const]
  refine congrArg (fun x : ℂ => x / Z N β k) (integral_congr_ae (ae_of_all _ fun U => ?_))
  dsimp only
  rw [total_apply,sum_mark,Layer.nil,one_mul,pow_zero,mul_one,mul_assoc,
    ← Complex.exp_add,source,centeredEnergy,Complex.ofReal_mul,Complex.ofReal_sub]
  congr 2
  ring

theorem Family.transform (q : Family lmt W b L) (k : ℤ) (t : ℝ) (e : 0 < δ) :
    ∀ᶠ i in lmt, ∀ z : ℂ, ‖z‖ ≤ t →
      ‖generating k (b i) (source (N:=W i) k (b i)) 0 z - 1‖ < δ := by
  filter_upwards [q.good,(q.regime k).center t e] with i g u z r
  have a := div_pos g.2.pos (Vpos (W i))
  rw [generated _ _ g.2.pos]
  apply u
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos a]
  exact mul_le_mul_of_nonneg_right r a.le

#print axioms center_cont
#print axioms source_cont
#print axioms generated
#print axioms Family.transform

end Physical

end YMCS.Marked.FiniteLevel.Flow
