import CornerLifts

/-!
# Identify the limiting positive form, including the reflected lattice offset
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
variable {α : Type*} {φ : Filter α} {G : α → Mesh 1} {H : ℝ}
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

lemma Tracks.card (s : Scalar l r) (t : Theory l F ψ) (e : Represents F ψ R₀)
    (g : Growing φ G) (v : Converges φ (fun i => sample l (G i)) χ) (x y : StateWord)
    {W : α → Fin (x.count + y.count) → Axis → ℤ}
    (h : Tracks φ G (pairPlan 2 x.data y.data) W) :
    Tendsto (fun i => recordAt l (G i) (pairPlan 2 x.data y.data) (W i)) φ
      (𝓝 (χ (cardPair x y))) := by
  let u := clock (((Multiples.room y).choose:ℝ)/3)
  have b : (cardPair x y).data = InfiniteBox.shift (pairPlan 2 x.data y.data) u := by
    simp only [cardPair,FourStrip.panel,NNReal.coe_zero,move_zero]
    rfl
  have a := (cardPair x y).upper
  rw [b] at a
  have q : (⟨_,InfiniteBox.shift (pairPlan 2 x.data y.data) u,a⟩ : StateWord) =
      cardPair x y := by
    simp only [← b]
    rfl
  rw [← q]
  exact h.transport s t e g a v

lemma list_duo (s : Scalar l r) (t : Theory l F ψ) (e : Represents F ψ R₀)
    (g : Growing φ G) (v : Converges φ (fun i => sample l (G i)) χ)
    (R : Fin m → StateWord) (c : Fin m → ℂ)
    {Y : α → (listBatch R c).Sites} (h : (listBatch R c).Follows φ G Y) :
    Tendsto (fun i => ((listBatch R c).duo 2).lattice
      ((listBatch R c).duoSites (Y i) 2) (G i) l) φ
        (𝓝 (FourStrip.contract c c (fun j k => reflection χ (R j) (R k)))) := by
  simp only [Batch.lattice,Batch.measure,Fintype.sum_prod_type,FourStrip.contract]
  refine tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ => ?_
  have z := Tracks.card s t e g v (R j) (R k)
    (W:=fun i => (listBatch R c).duoSites (Y i) 2 (j,k)) ((h.pair g.1 2) (j,k))
  rw [Choice.reflection,← mul_assoc]
  exact z.const_mul _

theorem Growing.positive [φ.NeBot] (g : Growing φ G) (s : Scalar l r) (t : Theory l F ψ)
    (e : Represents F ψ R₀) (v : Converges φ (fun i => sample l (G i)) χ)
    (R : Fin m → StateWord) (c : Fin m → ℂ) :
    0 ≤ FourStrip.contract c c (fun j k => reflection χ (R j) (R k)) :=
  have h := (listBatch R c).follows g.1
  ge_of_tendsto (list_duo s t e g v R c h) (h.positive g (list_future ..) l)

#print axioms Tracks.card
#print axioms list_duo
#print axioms Growing.positive

end YMCS.Marked.Corner.Clover
