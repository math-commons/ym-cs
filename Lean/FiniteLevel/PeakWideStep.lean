import PeakWideLink
/-!
# A one-edge estimate with the other, already changed links as spectators
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
open YMCS.Torus.Prediction
variable {M : Shape} {U : Field M} {o x y : Site M} {i j : Axis} {g f : SU}
variable {h t s r a b c l K G L R m q : ℝ} {n N : ℕ}
variable {u v w z : Colour.Triple} {X Y A B : Block}
variable {F : Axis → Uniform M} {V : Axis → Sections M}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)} {paths : Axis → List (Tap Axis)}
variable {D E H B₀ : Axis → Uniform M} {δ : ℝ}
variable {J d : ℝ} {W : Field M} {A₀ : Field M → ℝ}
variable {χ : Site M → ℝ} {Y₀ : Field M}
variable {g₀ g₁ f₀ f₁ : SU}
variable {T : Finset (Site M)}
open Filter
open scoped Topology

def onLinks (U W : Field M) (s : Finset (Site M × Axis)) : Field M :=
  fun e => if e ∈ s then W e else U e

def billAt (paths : Axis → List (Tap Axis)) (U W : Field M) (e : Site M × Axis) :=
  -⟪current U 1 (fieldResponse paths U) e.2 e.1,spin U W e.2 e.1⟫

structure AtEdge (U Y W : Field M) (e : Site M × Axis) (d : ℝ) : Prop where
  before : Moved U Y d
  after : Moved U W d
  fresh : Y e = U e
  same : ∀ f, f ≠ e → W f = Y f

def EdgeLaw (paths : Axis → List (Tap Axis)) (A₀ : Field M → ℝ) (r J : ℝ) :=
  ∀ U, Chart U r → ∀ d, 0 ≤ d → d ≤ 2*r^4 → ∀ (Y W : Field M) (e : Site M × Axis),
    AtEdge U Y W e d → A₀ W - A₀ Y ≤ billAt paths U W e + J*r^4*d

lemma Moved.onLinks (p : Moved U W d) (hd : 0 ≤ d) (s : Finset (Site M × Axis)) :
    Moved U (Lattice.onLinks U W s) d := by
  intro e
  unfold Lattice.onLinks
  split
  · exact p e
  rw [op.zero]
  exact hd

theorem EdgeLaw.partial_cost (a : EdgeLaw paths A₀ r J) (z : Chart U r) (hd : 0 ≤ d)
    (low : d ≤ 2*r^4) (p : Moved U W d) (s : Finset (Site M × Axis)) :
    A₀ (onLinks U W s) - A₀ U ≤ ∑ e ∈ s, (billAt paths U W e + J*r^4*d) := by
  induction s using Finset.induction_on with
  | empty => simp [show onLinks U W ∅ = U by funext e; simp [onLinks]]
  | @insert e s he ih =>
    have b : AtEdge U (onLinks U W s) (onLinks U W (insert e s)) e d := by
      refine ⟨p.onLinks hd _,p.onLinks hd _,by simp [onLinks,he],?_⟩
      exact fun f hf => by simp [onLinks,hf]
    have q := a U z d hd low _ _ _ b
    have w : billAt paths U (onLinks U W (insert e s)) e = billAt paths U W e := by
      rcases e with ⟨x,i⟩
      simp [billAt,spin,changeLink,onLinks]
    rw [sum_insert he]
    rw [w] at q
    linarith only [ih,q]

#print axioms EdgeLaw.partial_cost

end YMCS.Peak.Lattice
