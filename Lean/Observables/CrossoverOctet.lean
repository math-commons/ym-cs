import CrossoverProbeBound

/-!
# Obtain the uniform marked estimate for an octet of clover batches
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

open Frozen (Partition)
variable {m₀ : Fin n → ℕ} {O : α → Observation 1 m} {ξ : Locations m}

open Five.Exterior.Counts.Crossover (Scale Peer ListBound curve bases series BoundedOn
  innerLength markAt Probe)
open Five.Exterior.Counts
variable {H₁ : α → Mesh 1} {T₀ : α → ℕ} {A₀ : Fin d₀ → ℝ≥0}
variable {C₀ : ℝ}

def Batch.octant (B : Batch I) (Y : α → B.Sites) (G : α → Mesh 1)
    (l : ℕ) (H : ℝ) (i : α) :=
  oct (Discrete.initial G (H/2) i) (B.test (Y i) (G i) l)

theorem Batch.Follows.probe (a : B.Follows φ G Y)
    (w : Window φ G L₀ U₀ (stretch d₀ σ)) (p : Domain l d₀ σ)
    (g : Start l d₀ σ H) (u : Enough d₀ (σ*H))
    (b : ∀ i, Inside (B.plan i) (fun _ => H/2))
    (c : ∀ i, Clear (B.eight.plan i) (fun _ => H)) :
    ∃ C, Probe φ G l L₀ U₀ (B.octant Y G l H) C := by
  have e := length_tends w.mesh g.pos σ
  have i := (a.eight_tends w.mesh).cube l w.mesh g.pos c
  have U := (((Dominance.price_cont d₀).tendsto _).comp e).mul i.norm
  let C := Dominance.price d₀ (σ*H) * ‖B.eight.finite l (fun _ => H)‖
  refine ⟨_,Crossover.cube_bound (C:=|C|+1) w p ?_ ?_ (by positivity)⟩
  · filter_upwards [a.room w.mesh (half_pos g.pos) b,shorter w.mesh g.pos,
      w.fits g.pos] with i h v o
    exact ⟨_,Dominance.oct_squared (h.support _ _),by unfold lengthOf at o; omega⟩
  filter_upwards [g.begins w.mesh,u.late e,a.room w.mesh (half_pos g.pos) b,
    shorter w.mesh g.pos,w.fits g.pos,
    U.eventually_lt_const ((le_abs_self C).trans_lt (lt_add_one _))]
    with i j z h v o t
  have y := Dominance.upper_cube j (z.large j.floor)
    (Dominance.oct_squared (h.support (G i) l)) (by unfold lengthOf;omega) o
  rw [h.oct_box _ _ j.floor (by unfold lengthOf;omega)] at y
  exact y.trans t.le

#print axioms Batch.Follows.probe

end YMCS.Marked.Corner.Clover
