import DominanceInterval

/-!
# Compare the two limiting preparations on one nonzero stationary vector
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Filter
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Corner.Clover
open Torus Torus.Bridge Torus.Rigid
open Chart Half Reversal
open InfiniteBox InfiniteBox.Discrete
variable {N : Shape} {d e o i j : Axis} {x : Chart.Index} {r s n m l : ℕ}
variable {P : Pattern m} {U V : Input} {f g : Input → ℂ}
variable {w : Mesh 1} {L : Axis → ℕ}

variable {I J : Type} [Fintype I] [Fintype J]
variable {α : Type} {φ : Filter α} {G : α → Mesh 1} {H : ℝ}
variable {B : Batch I} {X : B.Sites}

variable {Y : α → B.Sites} {D : Period} {a : Plan m} {b : Plan n}
open ThermalBound (Scalar)
open Five.Exterior.Counts (Start)

open InfiniteBox.Space InfiniteBox.Multiples
open scoped NNReal InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : CommonTime.Flow E} {ψ : StateWord → E} {R₀ : E →L[ℂ] E →L[ℂ] E}
variable {u v : Period} {T : ℝ}
variable {z : ℂ}
variable {V₀ : Ultrafilter α} {φ₀ : Filter α}
open scoped ComplexOrder

open InfiniteBox.Choice (sumAt Converges reflection)
open InfiniteBox.Quantized (rows)
variable {R : Fin m → StateWord} {c₀ : Fin m → ℂ} {χ : StateWord → ℂ}
variable {Z : α → Fin m → Axis → ℤ}

open InfiniteBox.Choice (RepresentsLaw tests density density_own read_row row_tends Probability mixture)
variable {D₀ : E →ₗ[ℂ] ℂ} {S : Sectors F ψ R₀ n}

open Dominance (oct Squared Enough)
open Freeze (Supported With law)
open Five.Exterior.Counts (Thermodynamic Ready)
open Five.Exterior.Slab.AlongTime.Pressure (retile)
open Periodic (frozenValue firstVolume)
open Selected (Model)
variable {k t k₀ : ℕ} {σ μ M : ℝ} {q : Fin n → ℝ}
variable {h : Model l r n F ψ R₀}

open InfiniteBox.Frozen (FixedRank)
variable {d₀ : ℕ}

variable {p₀ : Fin n} {X₀ : E}

open Periodic (expandAt tiled regulator tile_grows)

open Dominance (stretchCost Frame)
open Five.Exterior.Counts (stretch toll)
variable {L₀ U₀ : α → ℕ} {ρ : ℝ} {q₁ : Fin n → ℝ}

variable {H₀ : ℝ}

variable {D₁ : ℝ}

variable {z₀ z₁ : ℂ}

theorem Passage.two (g : Passage φ G h d₀ k D₁ q q₁) (p : B.Positive) :
    Interval h q q₁ k d₀ D₁ (R₀ ((B.duo 0).part F ψ) (((B.duo 0).back 1).part F ψ)) := by
  have j : (B.duo 0).Future :=
    ⟨p.1.duo (p.2 0),(p.2 2).duo (by decide)⟩
  have a := Batch.spatial h.scalar h.theory h.rep j (by decide : (1:Axis) ≠ 2)
  refine interval_limit h a ?_
  filter_upwards [eventually_ge_atTop 0] with T u
  have w := g.four (p.slide (axis_nn 1 u))
  rwa [Batch.four,Batch.duo_slide _ (by decide : (0:Axis) ≠ 1)] at w

theorem Passage.one (g : Passage φ G h d₀ k D₁ q q₁) (p : B.Positive) :
    Interval h q q₁ k d₀ D₁ (B.finalVector F ψ R₀) := by
  have j : B.Future := ⟨p.1,p.2 2⟩
  have a := Batch.spatial h.scalar h.theory h.rep j (by decide : (0:Axis) ≠ 2)
  have b := Batch.spatial h.scalar h.theory h.rep (j.back (by decide : (1:Axis) ≠ 2))
    (by decide : (0:Axis) ≠ 2)
  have w : Continuous (fun x : E × E => R₀ x.1 x.2) :=
    (R₀.continuous.comp continuous_fst).clm_apply continuous_snd
  have c := w.continuousAt.tendsto.comp (a.prodMk_nhds b)
  refine interval_limit h c ?_
  filter_upwards [eventually_ge_atTop 0] with T u
  have z := g.two (p.slide (axis_nn 0 u))
  rw [Batch.duo_back,Batch.back_slide _ (by decide : (1:Axis) ≠ 0)] at z
  exact z


lemma confined_norm (h : Model l r n F ψ R₀) (y : Probability q)
    (a : h.S.proj p₀ X₀ = X₀) :
    ‖h.prepare q X₀‖^2 = q p₀ / h.S.weight p₀ * ‖X₀‖^2 := by
  change ‖(h.prepare q X₀:E)‖^2 = _
  rw [restricted q a,norm_smul,mul_pow,Selected.Model.coef,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (div_nonneg (y.1 _) (h.S.weight_pos _).le)]

lemma Interval.bounds (u : Interval h q q₁ k d₀ D₁ X₀) (y : Probability q)
    (y₁ : Probability q₁) (a : h.S.proj p₀ X₀ = X₀) (w : X₀ ≠ 0) :
    (k:ℝ)*q p₀ ≤ D₁*q₁ p₀ ∧ D₁*q₁ p₀ ≤ (d₀:ℝ)*h.S.weight p₀ := by
  have z := pow_pos (norm_pos_iff.mpr w) 2
  rw [Interval,confined_norm h y a,confined_norm h y₁ a,← mul_assoc,← mul_assoc D₁,
    ← mul_div_assoc,← mul_div_assoc D₁] at u
  exact ⟨(div_le_div_iff_of_pos_right (h.S.weight_pos _)).mp (le_of_mul_le_mul_right u.1 z),
    (div_le_iff₀ (h.S.weight_pos _)).mp (le_of_mul_le_mul_right u.2 z)⟩

#print axioms Passage.two
#print axioms Passage.one
#print axioms confined_norm
#print axioms Interval.bounds

end YMCS.Marked.Corner.Clover
