import DominanceSpace

/-!
# Convert the norm inequality into a comparison of multiplicities in one sector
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

lemma restricted (q : Fin n → ℝ) (a : h.S.proj p₀ X₀ = X₀) :
    (h.prepare q X₀:E) = h.coef q p₀ • X₀ := by
  apply h.eq
  intro i
  rw [h.project,map_smul]
  by_cases e : i=p₀
  · subst i;rfl
  have b := h.S.zero h.scalar h.theory h.rep e X₀
  rw [a] at b
  simp only [b,smul_zero]

lemma Controlled.bound (u : Controlled h q k X₀) (y : Probability q)
    (a : h.S.proj p₀ X₀ = X₀) (w : X₀ ≠ 0) :
    (k:ℝ)*q p₀ ≤ (r:ℝ)*h.S.weight p₀ := by
  have t : ‖h.prepare q X₀‖^2 = q p₀ / h.S.weight p₀ * ‖X₀‖^2 := by
    change ‖(h.prepare q X₀:E)‖^2 = _
    rw [restricted q a,norm_smul,mul_pow,Selected.Model.coef,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (div_nonneg (y.1 _) (h.S.weight_pos _).le)]
  rw [Controlled,t,← mul_assoc,← mul_div_assoc] at u
  exact (div_le_iff₀ (h.S.weight_pos _)).mp
    (le_of_mul_le_mul_right u (pow_pos (norm_pos_iff.mpr w) _))

lemma Batch.final_in (h : Model l r n F ψ R₀) (a : B.part F ψ = h.S.vec p₀) :
    h.S.proj p₀ (B.finalVector F ψ R₀) = B.finalVector F ψ R₀ := by
  have e : R₀ (h.S.vec p₀) (h.S.vec p₀) = h.S.vec p₀ :=
    h.S.own h.scalar h.theory h.rep _
  rw [Sectors.proj,finalVector,sidePair,a,h.rep.assoc h.scalar h.theory,
    h.rep.assoc h.scalar h.theory,e]

#print axioms restricted
#print axioms Controlled.bound
#print axioms Batch.final_in

end YMCS.Marked.Corner.Clover
