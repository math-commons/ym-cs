import LoopMarkedEmbed

/-!
# Tagged Taylor rows for the actual signed conditional density

A single common set of high parameters works for every external insertion.
The distinguished letter can represent all incoming monomials incident to a slot.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

variable {ι : Type} [Fintype ι] {r : ℝ}

theorem normalize (a : 0 < r) (D E F : (ι → Colour.Triple) → ℂ)
    (k : ℂ) (hk : k ≠ 0)
    (eq : ∀ X ∈ Gibbs.box ι r, D X = k*E X) (h : partition r E ≠ 0) :
    partition r D ≠ 0 ∧ response r D F = response r E F := by
  have same := (Gibbs.cube (I:=ι) (volume : Measure Colour.Triple) a).full.mono eq
  have z : partition r D = k*partition r E := by
    unfold partition
    rw [← integral_const_mul]
    exact integral_congr_ae same
  refine ⟨z.symm ▸ mul_ne_zero hk h,integral_congr_ae ?_⟩
  unfold partition at z
  filter_upwards [same] with X hx
  rw [TiltProduct.law,TiltProduct.law,z,hx,mul_div_mul_left _ _ hk]

open Cells Slice Slice.Continuation YMCS.Ward.Path
open Slice.ScoreRows Slice.ScoreRows.Propagation
open YMCS.MeanSeries YMCS.Occurrence
variable {l : ℕ+} {M : Shape} {J : Type} {m H σ τ β₀ t b ε δ : ℝ}
    {D : Field (fine l M) → ℝ} {G : Field (fine l M) → ℂ}
    (s : Scale l m H) (E : Branch l M β₀ τ D)
    {q : J → Scaled l M} (e : AngleSlot M ↪ J)
    (u : ∀ i, q (e i) = TwoFields.whereAt (TwoFields.corners l M) i)
    (c : σ ≤ rateOut s) (hσ : 0 ≤ σ)
    {β γ : Type} [Countable β] [Countable γ]
    {W : Input (Free l M) β Colour.Triple ℂ}
    {U : Input (Free l M) γ Colour.Triple ℂ}
    (B : Ribbon W (Slice.anchor l M) q σ) (C : Ribbon U (Slice.anchor l M) q σ)

def physical (E : Branch l M β₀ τ D) (t : ℝ)
    (G : Field (fine l M) → ℂ) (P : Parameters) (x : J → ℂ)
    {v : AngleSlot M → ℝ} (K : CoreForm E t v) (X : Modes l M) :=
  signedPacket K G P.t (P.δ/P.t) X * Complex.exp (source W P (B.eval x) X)

def Expansion (t b : ℝ) (G : Field (fine l M) → ℂ) (P : Parameters)
    (o : Scaled l M) : Prop :=
      ∃ T : AbsoluteSeries.A (J →₀ ℕ), SpatialCost.cost (Marked.anchor q hσ o) T ≤
        (1048576*P.t/P.δ)^2 ∧ ∀ x : J → ℂ, ∀ hx : ∀ j, ‖x j‖ ≤ 1,
        ∀ v : AngleSlot M → ℝ, ‖v‖ ≤ b → (∀ i, x (e i) = v i) → ∀ K : CoreForm E t v,
        partition (P.δ/P.t) (physical B E t G P x K) ≠ 0 ∧
        Evaluation.test (character x hx) T =
          response (P.δ/P.t) (physical B E t G P x K) (source U P (C.eval x))

def Packet (s : Scale l m H) (E : Branch l M β₀ τ D) (t b : ℝ)
    (G : Field (fine l M) → ℂ) (P : Parameters) : Prop :=
  ∀ [LinearOrder (Free l M)] {J β γ : Type} [Countable β] [Countable γ] {σ : ℝ} {q : J → Scaled l M}
    (e : AngleSlot M ↪ J), (∀ i, q (e i) = TwoFields.whereAt (TwoFields.corners l M) i) →
    σ ≤ rateOut s → ∀ (hσ : 0 ≤ σ) {W : Input (Free l M) β Colour.Triple ℂ}
    {U : Input (Free l M) γ Colour.Triple ℂ}
    (B : Ribbon W (Slice.anchor l M) q σ) (C : Ribbon U (Slice.anchor l M) q σ)
    (o : Scaled l M), (∀ a, o ∈ C.L a) → Distributed W P → Target U P →
    Expansion E e hσ B C t b G P o

theorem signed (src : ExactSource s E t b ε δ G) :
    ∃ P : Parameters, P.t = ε ∧ P.δ = δ ∧ P.r = highRadius s ∧ Packet s E t b G P := by
  obtain ⟨P,ξ,F,t₁,t₂,d,w,k⟩ := src
  refine ⟨P,t₁,t₂,d.radius,?_⟩
  intro _ J β γ _ _ σ q e u c hσ W U B C o z rv ru
  obtain ⟨T,f,y⟩ := weighted_ordinary s (TwoFields.corners l M) F e u c B C hσ o z d w rv ru
  refine ⟨T,f,?_⟩
  intro x hx v hv matchV K
  obtain ⟨g,mK⟩ := k v hv
  obtain ⟨r₀,m₀⟩ := mK K
  have co : Conversion.coord (unitPoint v g) = x ∘ e := by
    funext i
    rw [Conversion.coord,unitPoint,Occurrence.point,Function.comp_apply,matchV]
  obtain ⟨a,d₁⟩ := y x hx
  have key := normalize (div_pos (P.tp.trans_le P.td) P.tp) (physical B E t G P x K)
    (tinted s (TwoFields.corners l M) F e B P x) (source U P (C.eval x))
    _ r₀ (fun X hX => by
      rw [physical,m₀ X hX,co,mul_assoc]
      rfl) a
  exact ⟨key.1,d₁.trans key.2.symm⟩

#print axioms normalize
#print axioms signed
end YMCS.Torus.WilsonLoop.Marked
