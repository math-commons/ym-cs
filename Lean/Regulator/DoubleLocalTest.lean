import GibbsNormalized
import DeckRead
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


/-- The observable is defined on all upstairs triples, with its
restriction to repeated triples on the physical base. -/
def LocalTests {l : ℕ+} (a : Double M N) (height : Tall m M) (b R E : ℝ) (hb : 0 ≤ b)
    (f : Modes l M → ℝ) (g : Modes l N → ℝ) :=
  ∀ (o : Slice.Free l N) (h : Modes l N → ℝ) (v : Slice.Free l N → ℝ),
    Continuous h → (∀ x ∈ Gibbs.box (Slice.Free l N) R, 0 ≤ h x ∧ h x ≤ 1) →
    (∀ i, 0 ≤ v i) → Gibbs.Lip R h v →
    |Gibbs.integralMean volume R f (Gibbs.traceTest a.slot h) -
      Gibbs.integralMean volume R g h| ≤
      2*E + 4128*exp (-(b*m/4))*Conditioning.cost ((a.geometry l height).cell o hb) v

include hp diagonal perm in
theorem Double.test
  {t₀ : ℝ} (ht : 0 < t) (r : 1 ≤ R) (ent : ∀ x ∈ Gibbs.box (Slice.Free l M) R, Reenters t₀ ε (Comparison.displaced P t x))
  (f₀ : ∀ Z, 0 ≤ F₀ Z) (g₀ : ∀ Z, 0 ≤ G₀ Z)
  {b₀ : ℝ} (base : Gibbs.Density (selfCover l M) b₀ R (physicalPacket P F₀ t R))
  (full : Gibbs.Density (a.geometry l height) b R (physicalPacket Q G₀ t R))
  (hb : 0 ≤ b)
  (sym : ∀ x ∈ Gibbs.box (Slice.Free l N) R,
      G₀ ((a.finer l).roll (Comparison.displaced Q t x)) = G₀ (Comparison.displaced Q t x))
  {E : ℝ} (prior : ∀ U V, Angles (a.finer l) t₀ ε U V →
    |log (F₀ U)-log (G₀ V)/2| ≤ E) :
    LocalTests a height b R E hb (physicalPacket P F₀ t R) (physicalPacket Q G₀ t R) := by
  intro o h v hc unit y lip
  have e : ∀ x ∈ Gibbs.box (Slice.Free l N) R,
      physicalPacket Q G₀ t R (x ∘ flip p) = physicalPacket Q G₀ t R x :=
    fun x hx => a.exchange_packet p hp Q perm G₀ t R x (sym _ hx)
  have u := full.test (a.twins p hp) e volume triple_dim r hb (Nat.cast_nonneg _) o hc y lip
  obtain ⟨ii,ww⟩ := on_product base r
  obtain ⟨Int,Pos,_⟩ := a.gibbs p hp height full e r hb
  have r₀ := zero_lt_one.trans_le r
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ u)
  refine Gibbs.small_ratio (z := log (stationaryFactor volume P t R) -
    log (stationaryFactor volume Q t R)/2) ii Int ww Pos
      (Gibbs.trace_cont a.slot hc).measurable ?_
  filter_upwards [(Gibbs.cube (I := Slice.Free l M)
    (volume : Measure Colour.Triple) r₀).full] with z hz
  have lo := base.pos hz
  have hi := full.pos (Gibbs.pull_in hz a.slot)
  have lo' := packet_parts P F₀ ht r₀ f₀ lo
  have hi' := (packet_parts Q G₀ ht r₀ g₀ hi).1
  unfold Comparison.displaced at hi'
  rw [show Gibbs.pull a.slot z = z ∘ a.slot from rfl,a.diagonal_offset P Q diagonal,
    show (a.diagonalMap l (Slice.offset P t z)).ofLp = (Slice.offset P t z).ofLp ∘ a.slot from rfl,
    a.displace] at hi'
  have bounds := unit _ (Gibbs.pull_in hz a.slot)
  refine ⟨lo,Real.sqrt_pos.mpr hi,bounds.1,bounds.2,?_⟩
  have y₀ := prior _ _ ((a.finer l).angles (ent z hz))
  dsimp only [Gibbs.folded,physicalPacket]
  rw [show Gibbs.pull a.slot z = z ∘ a.slot from rfl,a.diagonal_offset P Q diagonal]
  erw [a.raw (heat τ t) U₀ V₀ (Slice.offset P t z).ofLp (cancelGaussian z)
    F₀ G₀ (stationary_pos P volume ht r₀) (stationary_pos Q volume ht r₀) lo'.1 hi' lo'.2]
  rw [add_sub_cancel_right]
  exact y₀

end Repeated
end
end YMCS.Torus.Vacuum.Forest
