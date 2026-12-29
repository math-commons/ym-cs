import StripCutWordBandLocalTrace
/-! First remove polynomial degree. The resulting three one-step quantities are entries in the actual signed regulator. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
variable {β : ℝ} {k : ℤ} {A B : ℕ} {u : Word A B d} {P : WilsonSlice.Mat H.J}

def short (β : ℝ) (k : ℤ) (u : Word A B d) (m s t : ℕ) :=
  (entryWord β k u u (m+(4*s-1-t)) t).re

lemma short_limit (p : 0 ≤ β) (k : ℤ) (u : Word A B d) (m s t : ℕ) :
    Tendsto (fun j => lattice β k j u m s t) atTop (𝓝 (short β k u m s t)) :=
  Complex.continuous_re.continuousAt.tendsto.comp (word_limit p k u u _ _)

lemma short_response (p : 0 ≤ β) (k : ℤ) (u : Word A B d) (m : ℕ)
    (a : 0 ≤ δ) (c : 0 < K) (h : 2*K ≤ (s:ℝ)) (r : 0 < s) :
    let F := short β k u m s
    response s δ K (F 0) (F 1) (F 2) ≤
    exp (8*K) * (F (2*s-1) + F (4*s-1) - 2*F (3*s-1)) := by
  have t := short_limit p k u m s
  have v := ((t 0).sub (t 1)).const_mul (s:ℝ)
  have w := (((t 0).add (t 2)).sub ((t 1).const_mul 2)).const_mul ((s:ℝ)^2)
  have i := (((v.sub ((t 0).const_mul (δ/4))).sub (w.div_const K)).const_mul δ)
  have j := (((t (2*s-1)).add (t (4*s-1))).sub ((t (3*s-1)).const_mul 2)).const_mul (exp (8*K))
  exact le_of_tendsto_of_tendsto i j (.of_forall fun l => lattice_response p k l u m a c h r)

lemma short_far (β : ℝ) (k : ℤ) (u : Word A B d) (m : ℕ) (r : 0 < s) :
    short β k u m s (2*s-1) + short β k u m s (4*s-1) - 2*short β k u m s (3*s-1) =
    exactValue β k u m (s-1) s 2 1 + exactValue β k u m (s-1) s 0 3 -
      2*exactValue β k u m (s-1) s 1 2 := by
  unfold short exactValue
  congr 1
  all_goals congr 1
  all_goals first | rfl | (congr 3 <;> omega)

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
