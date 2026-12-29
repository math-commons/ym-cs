import DeckLinear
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
open Slice.Continuation
variable (a : Double M N) (p : Slice.Free l N ≃ Slice.Free l M × Bool)
  (hp : ∀ i, (p i).1 = a.slot i)
  {A : Field (fine l M) → ℝ} {D : Field (fine l N) → ℝ}
  {U₀ : Field (fine l M)} {V₀ : Field M}
variable (P : Form (Slice.bare l M τ A V₀ U₀))
  (Q : Form (Slice.bare l N τ D (a.copy V₀) ((a.finer l).copy U₀)))

  (diagonal : ∀ x, Q.op (a.diagonalMap l x) = a.diagonalMap l (P.op x))
  (perm : ∀ y, Q.op (exchange p y) = exchange p (Q.op y))
  (F₀ : Field (fine l M) → ℝ) (G₀ : Field (fine l N) → ℝ)
  {b μ : ℝ} (height : Tall m M)

variable {Win : Comparison.Window l M} {Wide : Comparison.Window l N}

include hp diagonal perm in
/-- Compare the actual real cut applications, using arbitrary
gauge representatives for the two outputs. -/
theorem Double.read_angles
  {t₀ : ℝ} (ht : 0 < t) (r : 1 ≤ R) (ent : ∀ x ∈ Gibbs.box (Slice.Free l M) R, Reenters t₀ ε (Comparison.displaced P t x))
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
    Nonempty (PositiveStep F₀ G₀ (Angles (a.finer l) t₀ ε) 2
      (Win.cut.applyK (heat τ t) F₀ (rotate i V₀))
      (Wide.cut.applyK (heat τ t) G₀ (rotate j₀ (a.copy V₀)))
      (C*Forest.count M*exp (-μ*m))) := by
  have e : ∀ x ∈ Gibbs.box (Slice.Free l N) R,
      physicalPacket Q G₀ t R (x ∘ flip p) = physicalPacket Q G₀ t R x :=
    fun x hx => a.exchange_packet p hp Q perm G₀ t R x (sym _ hx)
  have low : Win.cut.applyK (heat τ t) F₀ (rotate i V₀) =
      ∫ z, physicalPacket P F₀ t R z ∂Conditioned.product volume R := by
    refine Eq.trans ?_ (actual_integral P F₀ w ht (zero_lt_one.trans_le r) f)
    apply Complex.ofReal_injective
    rw [congrFun (Win.cast _ F₀) _,congrFun (Win.cast _ F₀) _]
    exact (Win.closed f hs).inv i _
  have high : Wide.cut.applyK (heat τ t) G₀ (rotate j₀ (a.copy V₀)) =
      ∫ z, physicalPacket Q G₀ t R z ∂Conditioned.product volume R := by
    refine Eq.trans ?_ (actual_integral Q G₀ y ht (zero_lt_one.trans_le r) g)
    apply Complex.ofReal_injective
    rw [congrFun (Wide.cast _ G₀) _,congrFun (Wide.cast _ G₀) _]
    exact (Wide.closed g hs).inv j₀ _

  obtain ⟨ii,ww⟩ := on_product base r
  obtain ⟨u,v,_,_,ee⟩ := a.gibbs p hp height full e r hb
  have r₀ := zero_lt_one.trans_le r
  let E := Comparison.multiplicity l * Forest.count M * (288*exp (-(b*m/4)))
  refine ⟨{
    Ω := Modes l M
    μ := Conditioned.product volume R
    base := physicalPacket P F₀ t R
    folded := Gibbs.folded a.slot (physicalPacket Q G₀ t R)
    first := ii
    second := u
    val := low
    pos := low.symm ▸ ww
    lift_pos := v
    J := log (stationaryFactor volume P t R) - log (stationaryFactor volume Q t R)/2
    τ := 0
    localCost := E
    cost := ?_
    raw := ?_
    independent := ?_
  }⟩
  · rw [a.stationary_price P Q ht r₀]
    exact fold_cost k₀ j k₁ price (a.linear_price p hp P Q diagonal height hγ rows) rfl
  · filter_upwards [(Gibbs.cube (I := Slice.Free l M)
      (volume : Measure Colour.Triple) r₀).full] with z hz
    have lo := base.pos hz
    have hi := full.pos (Gibbs.pull_in hz a.slot)
    have lo' := packet_parts P F₀ ht r₀ f₀ lo
    have hi' := (packet_parts Q G₀ ht r₀ g₀ hi).1
    unfold Comparison.displaced at hi'
    rw [show Gibbs.pull a.slot z = z ∘ a.slot from rfl,a.diagonal_offset P Q diagonal,
      show (a.diagonalMap l (Slice.offset P t z)).ofLp = (Slice.offset P t z).ofLp ∘ a.slot from rfl,
      a.displace] at hi'
    refine ⟨lo,Real.sqrt_pos.mpr hi,_,_,(a.finer l).angles (ent z hz),?_⟩
    dsimp only [Gibbs.folded,physicalPacket]
    rw [show Gibbs.pull a.slot z = z ∘ a.slot from rfl,a.diagonal_offset P Q diagonal]
    exact a.raw (heat τ t) U₀ V₀ (Slice.offset P t z).ofLp (cancelGaussian z)
      F₀ G₀ (stationary_pos P volume ht r₀) (stationary_pos Q volume ht r₀) lo'.1 hi' lo'.2
  · rw [high]
    exact singlePatch ee

end Repeated

end
end YMCS.Torus.Vacuum.Forest
