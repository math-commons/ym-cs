import DeckPacket
import DeckWilson
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}

open YMCS.HighForm


variable (a : Double M N) (p : Slice.Free l N ≃ Slice.Free l M × Bool)
  (hp : ∀ i, (p i).1 = a.slot i)
  {A : Field (fine l M) → ℝ} {D : Field (fine l N) → ℝ}
  {U₀ : Field (fine l M)} {V₀ : Field M}
  (inc : ∀ᶠ x in 𝓝 (0 : Space2 l M),
      D ((a.finer l).copy (Slice.displace l M U₀ x.ofLp)) =
        2*A (Slice.displace l M U₀ x.ofLp))
  (same : ∀ᶠ y in 𝓝 (0 : Space2 l N),
      D ((a.finer l).roll (Slice.displace l N ((a.finer l).copy U₀) y.ofLp)) =
        D (Slice.displace l N ((a.finer l).copy U₀) y.ofLp))


variable (P : Form (Slice.bare l M τ A V₀ U₀))
  (Q : Form (Slice.bare l N τ D (a.copy V₀) ((a.finer l).copy U₀)))
  (F₀ : Field (fine l M) → ℝ) (G₀ : Field (fine l N) → ℝ)
  {b μ : ℝ} (height : Tall m M)

variable {Win : Comparison.Window l M} {Wide : Comparison.Window l N}

include inc same in
/-- Compare the actual real cut applications, using arbitrary
gauge representatives for the two outputs. -/
theorem Double.interact
  (ht : 0 < t) (r : 1 ≤ R) (ent : Enters P t R ε)
  (f₀ : ∀ Z, 0 ≤ F₀ Z) (g₀ : ∀ Z, 0 ≤ G₀ Z)
  {b₀ : ℝ} (base : Gibbs.Density (selfCover l M) b₀ R (physicalPacket P F₀ t R))
  (full : Gibbs.Density (a.geometry l height) b R (physicalPacket Q G₀ t R))
  (hb : 0 ≤ b) (hγ : 0 ≤ γ) (k₀ : 0 ≤ K)
  (j : μ ≤ b/4) (k₁ : μ ≤ γ)
  (price : Comparison.multiplicity l * (288+K/2) ≤ C)
  (rows : ∀ i j,
    exp (γ*dist (anchor l N i) (anchor l N j)) *
      ∑ c : Axis, |applyReal Q.symm Real.log (pulse j c) i c| ≤ K)

    (f : Admitted (fun Z => (F₀ Z:ℂ))) (g : Admitted (fun Z => (G₀ Z:ℂ)))
    (w : Identifies Win P t R) (y : Identifies Wide Q t R)
    (sym : ∀ x ∈ Gibbs.box (Slice.Free l N) R,
      G₀ ((a.finer l).roll (Comparison.displaced Q t x)) = G₀ (Comparison.displaced Q t x))
    (hs : 0 ≤ heat τ t) (i : Frames M) (j₀ : Frames N) :
    Nonempty (PositiveStep F₀ G₀ (Circle (a.finer l) ε) 2
      (Win.cut.applyK (heat τ t) F₀ (rotate i V₀))
      (Wide.cut.applyK (heat τ t) G₀ (rotate j₀ (a.copy V₀)))
      (C*Forest.count M*exp (-μ*m))) := by
  obtain ⟨p,hp⟩ := a.modes l
  have d := a.turn_bare (V₀ := V₀) (τ := τ) p hp same
  have e : ∀ x ∈ Gibbs.box (Slice.Free l N) R,
      physicalPacket Q G₀ t R (x ∘ flip p) = physicalPacket Q G₀ t R x :=
    fun x hx => a.turn_packet p hp d Q G₀ t R x (sym _ hx)
  refine a.positive p hp inc d P Q F₀ G₀ height ht r ent f₀ g₀ base full hb hγ k₀
    j k₁ price rows e ?_ ?_
  · refine Eq.trans ?_ (actual_integral P F₀ w ht (zero_lt_one.trans_le r) f)
    apply Complex.ofReal_injective
    rw [congrFun (Win.cast _ F₀) _,congrFun (Win.cast _ F₀) _]
    exact (Win.closed f hs).inv i _
  · refine Eq.trans ?_ (actual_integral Q G₀ y ht (zero_lt_one.trans_le r) g)
    apply Complex.ofReal_injective
    rw [congrFun (Wide.cast _ G₀) _,congrFun (Wide.cast _ G₀) _]
    exact (Wide.closed g hs).inv j₀ _

end Repeated

end
end YMCS.Torus.Vacuum.Forest
