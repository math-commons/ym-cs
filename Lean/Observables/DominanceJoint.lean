import DominancePassage

/-!
# Joint regulator correlations use the same reflected forms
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

variable {x₀ y₀ : StateWord}

lemma joint_card (h : Model l r n F ψ R₀) (v : Growing φ G)
    (y : Choice.Converges φ (Periodic.regulator l G) χ) (x₀ y₀ : StateWord)
    {X : α → Fin (x₀.count + y₀.count) → Axis → ℤ}
    (u : Tracks φ G (pairPlan 2 x₀.data y₀.data) X) :
    Tendsto (fun i => recordAt l (G i) (pairPlan 2 x₀.data y₀.data) (X i)) φ
      (𝓝 (χ (cardPair x₀ y₀))) := by
  let w := clock (((Multiples.room y₀).choose:ℝ)/3)
  have e : (cardPair x₀ y₀).data = InfiniteBox.shift (pairPlan 2 x₀.data y₀.data) w := by
    simp only [cardPair,FourStrip.panel,NNReal.coe_zero,move_zero]
    rfl
  have a := (cardPair x₀ y₀).upper
  rw [e] at a
  have q : (⟨_,InfiniteBox.shift (pairPlan 2 x₀.data y₀.data) w,a⟩ : StateWord) =
      cardPair x₀ y₀ := by simp only [← e];rfl
  rw [← q]
  exact (Periodic.tracks_agree h v u a).read y

lemma Batch.Follows.joint (a : B.Follows φ G Y) (p : B.Future)
    (h : Model l r n F ψ R₀) (q₀ : Probability q)
    (v : Growing φ G)
    (y : Choice.Converges φ (Periodic.regulator l G) (mixture h.S q)) :
    Tendsto (fun i => (B.duo 2).lattice (B.duoSites (Y i) 2) (G i) l) φ
      (𝓝 (↑(B.magnitude h q):ℂ)) := by
  rw [Batch.magnitude_eq B h q₀]
  simp only [lattice,measure,Fintype.sum_prod_type,duo,mul_assoc]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  rw [liftWord,dif_pos (p.upper i),liftWord,dif_pos (p.upper j)]
  have e := joint_card h v y ⟨_,_,p.upper i⟩ ⟨_,_,p.upper j⟩ ((a.pair v.1 2) (i,j))
  exact ((e.const_mul (signAt 2 (B.plan j))).const_mul (conj (B.coeff j))).const_mul (B.coeff i)

theorem Passage.magnitude (b : Passage φ G h d₀ k D₁ q q₁) (p : B.Positive) :
    (k:ℝ)*B.four.magnitude h q ≤ D₁*B.four.magnitude h q₁ ∧
      D₁*B.four.magnitude h q₁ ≤ (d₀:ℝ)*‖B.eight.limit l‖ := by
  obtain ⟨_,_,_,w,_⟩ := b.window
  have a := B.follows w.mesh
  have f := (a.pair w.mesh 0).pair w.mesh 1
  exact b.reflect a (f.selected p.four h b.first w.mesh b.before)
    (f.joint p.four h b.second w.growing b.during) p

#print axioms joint_card
#print axioms Batch.Follows.joint
#print axioms Passage.magnitude

end YMCS.Marked.Corner.Clover
