import DoublePoint
import DoubleCost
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
  (deck : ∀ᶠ y in 𝓝 (0 : Space2 l N),
    Slice.bare l N τ D (a.copy V₀) ((a.finer l).copy U₀) (exchange p y) =
    Slice.bare l N τ D (a.copy V₀) ((a.finer l).copy U₀) y)


variable (P : Form (Slice.bare l M τ A V₀ U₀))
  (Q : Form (Slice.bare l N τ D (a.copy V₀) ((a.finer l).copy U₀)))
  (F₀ : Field (fine l M) → ℝ) (G₀ : Field (fine l N) → ℝ)
  {b μ : ℝ} (height : Tall m M)

def selfCover (l : ℕ+) (M : Shape) : Conditioning.Cover (Slice.Free l M) (Slice.Free l M) 0 where
  proj := id
  d i j := dist (anchor l M i) (anchor l M j)
  pos _ _ := dist_nonneg
  tri _ _ _ := dist_triangle _ _ _
  sym _ _ := dist_comm _ _
  sep _ _ _ _ := dist_nonneg

include hp inc deck in
/-- A genuine comparison record, including the inherited density.
The previous comparison is not used to construct this step. -/
theorem Double.positive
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

    (sym : ∀ x ∈ Gibbs.box (Slice.Free l N) R,
      physicalPacket Q G₀ t R (x ∘ flip p) = physicalPacket Q G₀ t R x)
    {x y : ℝ}
    (low : x = ∫ z, physicalPacket P F₀ t R z ∂Conditioned.product volume R)
    (high : y = ∫ z, physicalPacket Q G₀ t R z ∂Conditioned.product volume R) :
    Nonempty (PositiveStep F₀ G₀ (Circle (a.finer l) ε) 2 x y
      (C*Forest.count M*exp (-μ*m))) := by
  obtain ⟨i,w⟩ := on_product base r
  obtain ⟨u,v,_,_,e⟩ := a.gibbs p hp height full sym r hb
  have d := zero_lt_one.trans_le r
  let E := Comparison.multiplicity l * Forest.count M * (288*exp (-(b*m/4)))
  refine ⟨{
    Ω := Modes l M
    μ := Conditioned.product volume R
    base := physicalPacket P F₀ t R
    folded := Gibbs.folded a.slot (physicalPacket Q G₀ t R)
    first := i
    second := u
    val := low
    pos := low.symm ▸ w
    lift_pos := v
    J := log (stationaryFactor volume P t R) - log (stationaryFactor volume Q t R)/2
    τ := 0
    localCost := E
    cost := ?_
    raw := ?_
    independent := ?_
  }⟩
  · rw [a.stationary_price P Q ht d]
    exact fold_cost k₀ j k₁ price (a.log_det p hp inc deck P Q height hγ rows) rfl
  · filter_upwards [(Gibbs.cube (I := Slice.Free l M)
      (volume : Measure Colour.Triple) d).full] with z hz
    exact a.point p hp inc deck P Q F₀ G₀ ht d ent f₀ g₀ hz (base.pos hz)
      (full.pos (Gibbs.pull_in hz a.slot))
  · rw [high]
    exact singlePatch e

end Repeated

end
end YMCS.Torus.Vacuum.Forest
