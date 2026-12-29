import PairJoined

/-!
# The second moment of the stationary pair is bounded by eight insertions
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
open MeasureTheory
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length priceAt)
open ThermalBound (Scalar)
open Five Five.Exterior
open scoped InnerProductSpace ComplexConjugate ComplexOrder
variable {N : Shape} {r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}

variable {F G : Field N → ℂ} {β : ℝ} {k : ℤ}
variable {ι : Type} {U : Filter ι} {A : ι → Plan m} {D : ι → ℝ}

variable {u v : ℝ}

open Free
variable {a b c d : ℕ}
open BoxControl (small quoted)
open LimitRank (Fast pref)
variable {z μ : ℝ} {E : ℕ → ℝ}


variable {q o : ℕ}

open Elementary (atom upright mixed diagonal signal mixed_sign diagonal_sign)
variable {p₀ : Label} {τ : ℝ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {φ : StateWord → V} {L : CommonTime.Flow V}

variable {c₀ : Span}

open Space (joined axis)
open Multiples (profile merge)
open FourStrip (Rel)
open scoped NNReal
variable {e : Fin q ≃ T × Fin m}

variable [CompleteSpace V]
variable {B : ℕ → ℝ} {w₀ : ι → ℝ}

def field (L : CommonTime.Flow V) (φ : StateWord → V) (p : Label) (a : 0 < τ) :=
  profile L φ (probe p a) (probe p a)

theorem profile_limit (s : Scalar l r) (g : Theory l L φ) (p : Label) (a : 0 < τ) :
    Tendsto (fun u => rectangleValue l p τ u) atTop (𝓝 (‖field L φ p a‖^2)) := by
  have e := (Multiples.merge_limit s g (probe p a) (probe p a) (probe p a) (probe p a)).norm
  simp only [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,
    Complex.norm_real,Real.norm_eq_abs,abs_pow,abs_norm] at e
  have b : Tendsto (fun u : ℝ => 2*u) atTop atTop := tendsto_id.const_mul_atTop two_pos
  exact (e.comp b).congr' ((eventually_gt_atTop 0).mono fun _ z => joined_norm g p a z)

theorem field_bound (u : Stable l E n) (s : Scalar l r) (g : Theory l L φ) (p : Label)
    (a : 0 < τ) (h : Room (siteWord p τ) (2*n)) :
    ‖field L φ p a‖ ≤ exp (12*E n)*cap l (siteWord p τ) (2*n) := by
  apply le_of_sq_le_sq _ (mul_nonneg (exp_pos _).le (cap_nn ..))
  refine le_of_tendsto (profile_limit s g p a) ?_
  filter_upwards [eventually_ge_atTop 1] with v b
  exact (plateau_bound g p a b).trans (rectangle_bound u s p a h)

lemma field_mean (g : Theory l L φ) (p : Label) (a : 0 < τ) :
    ⟪φ empty,field L φ p a⟫_ℂ = (‖InfiniteBox.gram l (siteWord p τ) (siteWord p τ)‖:ℂ) := by
  have w := point_norm g p a ![1,1,0]
  unfold normalPair at w
  rw [field,Multiples.coord g,inner_self_eq_norm_sq_to_K,
    InfiniteBox.gram,norm_mul,pair_norm_one,one_mul,site_shift,w]
  simp [state,probe]

#print axioms profile_limit
#print axioms field_bound
#print axioms field_mean

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
