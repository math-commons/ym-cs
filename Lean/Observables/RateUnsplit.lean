import RateTiles

/-!
# Permanent counts recover the thermodynamic sector masses under refinement
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical NNReal ComplexConjugate
namespace YMCS.Marked.Corner.Clover.Rate
open Five.Exterior.Counts.Crossover (Peer Scale bases bases_pos curve series volumeAt Least
  recover_finite monoSum monoSum_eq spectrumSet monoSum_curve multiplicity)
open InfiniteBox
open InfiniteBox.Choice (Probability mixture character)
open InfiniteBox.Selected (Model)
open InfiniteBox.Multiples (Sectors)
open Torus Torus.ShortTrace Torus.ObservationGrid
variable {l d n m k s t : ℕ} {x y z σ : ℝ} {i j : Fin m} {a b : Fin m → ℝ}
variable {α : Type} {φ : Filter α} {V : Ultrafilter α} {G H : α → Mesh 1}
variable {L T U : α → ℕ} {S₀ : Finset ℝ} {c : ℝ → ℝ}

open Five.Exterior.Counts.Crossover (longer)
variable {f : Mesh 1 → ℝ}

variable {G₁ H₁ : α → Mesh 1} {L₁ T₁ : α → ℕ}
variable {p q : ℝ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : CommonTime.Flow E} {ψ : StateWord → E} {R₀ : E →L[ℂ] E →L[ℂ] E}
variable {r : ℕ} {h : Model l r n F ψ R₀} {p₀ i₀ : Fin n} {R : Fin n → StateWord}
open Periodic (RealTest regulator)
variable {D : RealTest h.S p₀ R} {q₀ : Fin n → ℝ}
variable {A₀ : Fin d → ℝ≥0} {C₀ : Fin n → ℝ → ℝ}
variable {W : α → Mesh 1}

variable {J₀ : α → ℂ} {x₀ : StateWord}
variable {O : α → Observation 1 m} {ξ : Locations m} {u₀ : Period}
variable (P : Parameters d D)

open Periodic (expandAt tiled firstVolume)
open Discrete (number from_bind bind_limit)
open Five.Exterior.Slab.AlongTime.Pressure (retile)
open Five.Exterior.Counts (Thermodynamic)
variable {μ : ℝ} {w : Mesh 1}

def Parameters.permanent (a : ℝ) (i : Fin n) :=
  (univ.filter (fun j => P.rate i j a = 0)).card

lemma tile_size (w : Mesh 1) : Tendsto (fun t => size (retile w t)) atTop atTop := by
  have v : Tendsto (fun t : ℕ => (t:ℝ)^3) atTop atTop :=
    (tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  refine (v.const_mul_atTop (pow_pos w.pos 3)).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with j a
  simp only [size,volumeAt,number,retile,max_eq_right a]
  change w.a^3 * (j:ℝ)^3 = w.a^3 * ((j:ℝ)*j*j)
  ring

lemma Parameters.freeze (w : Mesh 1) (i : Fin n) :
    Tendsto (fun t => P.weight w.a (size (retile w t)) i) atTop (𝓝 (P.permanent w.a i:ℝ)) := by
  have y (j : Fin (P.copies i)) : Tendsto
      (fun t => Real.exp (-(P.rate i j w.a * size (retile w t)))) atTop
      (𝓝 (if P.rate i j w.a = 0 then (1:ℝ) else 0)) := by
    by_cases e : P.rate i j w.a = 0
    · simp [e]
    have u : 0 < P.rate i j w.a := lt_of_le_of_ne (coefficient_nn _ _ _) (Ne.symm e)
    rw [if_neg e]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tile_size w).const_mul_atTop u)
  unfold permanent
  simp_rw [P.formula]
  rw [← sum_boole]
  exact tendsto_finsetSum _ fun i _ => y i

theorem Parameters.permanent_limit (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (u : Frozen.FixedRank φ G l k)
    (e : Choice.Converges φ (firstVolume l G) (mixture h.S q₀)) (p : Probability q₀) (i : Fin n) :
    Tendsto (fun j => (P.permanent (G j).a i:ℝ)) φ (𝓝 (k*q₀ i)) := by
  have w := contribute P.least D i (P.counts i) (tile_scale v) (tile_reading (h:=h) v u e p)
  refine from_bind (ψ:=expandAt) (.of_forall fun j => ⟨Periodic.expand_live j,?_⟩) w
  rw [expandAt,tendsto_map'_iff]
  exact P.freeze (G j) i

#print axioms tile_size
#print axioms Parameters.freeze
#print axioms Parameters.permanent_limit

end YMCS.Marked.Corner.Clover.Rate
