import BellNatural
/-!
# A subsequential Gaussian law with its actual limiting variance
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

namespace Bell
variable {R h s a w : ℝ}

def Law (lmt : Filter I) (W : I → Shape) (k : ℤ) (b : I → ℝ) (s : ℝ) : Prop :=
  ∀ t δ : ℝ, 0 < δ → ∀ᶠ i in lmt, ∀ z : ℂ, ‖z‖ ≤ t →
    ‖tr (W i) k (b i) (natural (W i) (b i)) z - gaussian s z‖ < δ

lemma uniform_gaussian {g : I → ℝ} (u : Tendsto g lmt (𝓝 s)) (t : ℝ) (e : 0 < δ) :
    ∀ᶠ i in lmt, ∀ z : ℂ, ‖z‖ ≤ t → ‖gaussian (g i) z - gaussian s z‖ < δ := by
  have c : Continuous (fun z : ℝ × ℂ => gaussian z.1 z.2) := by
    unfold gaussian quadratic
    fun_prop
  have f := (isCompact_Icc (a:=s-1) (b:=s+1)).prod (isCompact_closedBall (0:ℂ) t)
  obtain ⟨ε,p,r⟩ := Metric.uniformContinuousOn_iff.mp
    (f.uniformContinuousOn_of_continuous c.continuousOn) δ e
  filter_upwards [u.eventually (Icc_mem_nhds (sub_one_lt s) (lt_add_one s)),
    Metric.tendsto_nhds.mp u ε p] with i v x z l
  have y : z ∈ Metric.closedBall (0:ℂ) t := by simpa using l
  have d := r (x:=(g i,z)) ⟨v,y⟩ (y:=(s,z)) ⟨⟨by linarith,by linarith⟩,y⟩
    (by simp [Prod.dist_eq,x])
  rwa [dist_eq_norm] at d

theorem Central.law (u : Central lmt W k b a) (e : 0 < a) (q : Family lmt W b L)
    (f : Tendsto (fun i => heat (W i) k (b i)) lmt (𝓝 s)) : Law lmt W k b s := by
  intro t δ d
  filter_upwards [u.approx e q t (half_pos d),uniform_gaussian f t (half_pos d)] with i v y z j
  exact lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ _ _)
    ((add_lt_add (v z j) (y z j)).trans_eq (add_halves δ))

theorem Law.moments (u : Law lmt W k b s) (d : ℕ) :
    Tendsto (fun i => expectation (N:=W i) (b i) k (fun U =>
      atom k (b i) (natural (W i) (b i)) U ^ d)) lmt (𝓝 (wickMoment s d)) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  have f : 0 < (d.factorial:ℝ) := by positivity
  filter_upwards [u 1 _ (div_pos (half_pos e) f)] with i a
  have w := entire (W i) k (b i) (natural (W i) (b i))
  have v := gaussian_entire s
  have y := cauchy one_pos d (fun z _ => (w.sub v) z) (fun z m => (a z m).le)
  rw [iteratedDeriv_sub w.contDiff.contDiffAt v.contDiff.contDiffAt,tr,raw_deriv _ _ (cont _ _ _ _),
    gaussian_moment,one_pow,div_one,mul_div_cancel₀ _ f.ne'] at y
  rw [dist_eq_norm]
  exact y.trans_lt (half_lt_self e)

#print axioms uniform_gaussian
#print axioms Central.law
#print axioms Law.moments
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
