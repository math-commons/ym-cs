import DominanceWrap

/-!
# Evaluate the local reflected octet on finite and infinite clover batches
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

def Batch.frozen (B : Batch I) (X : B.Sites) (w : Mesh 1) (l : ℕ) :=
  ∑ i, B.coeff i * frozenValue l w (B.plan i) (X i)

lemma Batch.frozen_limit (B : Batch I) (X : B.Sites) (g : Thermodynamic (beta 1 w.a) l k μ) :
    Tendsto (fun t => B.measure X (dim t t t) w l) atTop (𝓝 (B.frozen X w l)) := by
  refine tendsto_finsetSum _ fun i _ => Tendsto.const_mul _ ?_
  refine (Periodic.frozen_value g (B.plan i) (X i)).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with t a
  rw [recordAt,Periodic.retile_eq w a]
  rfl

lemma Batch.Room.support (b : B.Room X s) (w : Mesh 1) (l : ℕ) (d : Axis) :
    With d s (B.test X w l) :=
  ⟨⟨B.test_cont X w l,s,b.local_test w l⟩,b.local_test w l d⟩

lemma Batch.Room.oct_box (b : B.Room X s) (w : Mesh 1) (l : ℕ)
    (a : 2 ≤ t) (p : s < t) :
    cubeRead (beta 1 w.a) l (oct s (B.test X w l)) t =
      B.eight.measure (B.eightSites X) (dim t t t) w l := by
  have y : ∀ d, s < (dim t t t d).val := by
    intro d
    fin_cases d <;> exact p.trans_eq (ShortTrace.length_val (by omega : 0 < t)).symm
  rw [cubeRead,atBox,Dominance.signed_octet (b.support w l) y,Dominance.mirrors,b.on_field,
    Batch.twice_read,Batch.twice_read,Batch.twice_read,Batch.read_eq]

lemma Batch.Room.oct_law (b : B.Room X s) (g : Thermodynamic (beta 1 w.a) l k μ) :
    law (beta 1 w.a) l (oct s (B.test X w l)) =
      B.eight.frozen (B.eightSites X) w l := by
  refine Tendsto.limUnder_eq ((B.eight.frozen_limit (B.eightSites X) g).congr' ?_)
  filter_upwards [eventually_ge_atTop 2,eventually_gt_atTop s] with t a z
  exact (b.oct_box w l a z).symm

#print axioms Batch.frozen_limit
#print axioms Batch.Room.support
#print axioms Batch.Room.oct_box
#print axioms Batch.Room.oct_law

end YMCS.Marked.Corner.Clover
