import FrozenAlignment

/-!
# Separation limits for prepared continuum states
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Filter
open scoped Topology ComplexConjugate Classical ComplexOrder NNReal InnerProductSpace
namespace YMCS.Marked.InfiniteBox.Frozen
open Torus Torus.Bridge Torus.Rigid
open Discrete
open Corner.Clover (Growing Tracks recordAt)
open Choice (Converges mixture Probability Tests sumAt character)
open Selected (Model)
open Multiples (Sectors)
variable {α β : Type} {φ : Filter α} {η : α → Filter β} {G : α → Mesh 1}
variable {r s n m l : ℕ} {a : Plan m} {D : Period} {u : Period}
variable {O : α → Observation 1 m} {Y : α → Locations m} {D₀ : α → Period}
variable {p : Fin m → Label} {ξ : Locations m}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : CommonTime.Flow E} {ψ : StateWord → E} {R₀ : E →L[ℂ] E →L[ℂ] E}
variable {h : Model l r n F ψ R₀} {S : Sectors F ψ R₀ n} {q : Fin n → ℝ}
variable {A : α → StateWord → ℂ} {C : β → StateWord → ℂ} {f : α → ℂ} {g : β → ℂ}
variable {V : Ultrafilter α} {W : Ultrafilter β}
variable {χ : StateWord → ℂ} {x : StateWord} {R : Fin m → StateWord}


open Corner
open Corner.Clover (pairPlan reverseTick endView mirrorField signAt)
open Corner.Freeze (With Supported push face back law remoteValue)
open Five.Exterior.Counts (Thermodynamic)
open Five.Exterior.Slab.AlongTime.Pressure (retile)
open Torus.Bridge.Chart (dim Input input)
open Multiples (cardPair)
open Choice (reflection)
variable {w : Mesh 1} {μ : ℝ} {k j t : ℕ} {c b : ℂ} {N : Shape}
variable {Z : Fin m → Axis → ℤ} {Z₀ : α → Fin m → Axis → ℤ}
variable {a' : Plan n} {Z' : Fin n → Axis → ℤ}
variable {f₀ g₀ : Input → ℂ}

open Half XJ XJ.Match XJ.Match.Cross.Gram.Board
variable {x₀ y₀ : StateWord}

variable {Z₂ : α → Fin n → Axis → ℤ} {S₀ : α → ℕ} {H : ℝ} {τ : ℝ≥0}
variable {X₀ X₁ : α → Input → ℂ} {U : α → ℕ}
open Periodic (firstVolume frozenValue)

lemma horizontal (h : Model l r n F ψ R₀) (a : Probability q) (x y : StateWord) :
    Tendsto (fun j : ℕ => reflection (mixture h.S q) (advance x j) y) atTop
      (𝓝 (h.limit q x y)) := by
  have u := ((h.prepare q).continuous.tendsto _).comp
    (Crossing.horizontal h.scalar h.theory (ψ x))
  rw [← h.fixed_inner a]
  have d : Tendsto (fun j : ℕ => h.words q (advance x j)) atTop
      (𝓝 (Space.vacuumPart (h.flow q) (h.words q x))) := by
    simp only [Selected.Model.words,h.fixedPart]
    refine u.congr fun j => ?_
    change h.prepare q (F.T j (ψ x)) = h.prepare q (ψ (advance x j))
    rw [h.theory.shifts.2]
  exact ((tendsto_const_nhds (x:=h.words q y)).inner (𝕜:=ℂ) d).congr
    fun j => h.inner a y (advance x j)

lemma by_approximation {B : ℕ → ℂ} {D : ℕ → ℝ}
    (v : Tendsto B atTop (𝓝 c)) (w : Tendsto D atTop (𝓝 0))
    (p : ∀ᶠ j in atTop, ∃ (A : α → ℂ) (L : α → ℝ),
      Tendsto A φ (𝓝 (B j)) ∧ Tendsto L φ (𝓝 (D j)) ∧
      ∀ᶠ i in φ, ‖A i - f i‖ ≤ L i) : Tendsto f φ (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  have t := w.add (v.dist (tendsto_const_nhds (x:=c)))
  rw [dist_self,add_zero] at t
  obtain ⟨j,⟨A,L,b,e,k⟩,d⟩ := (p.and (t.eventually (gt_mem_nhds pos))).exists
  filter_upwards [k,(e.add (b.dist (tendsto_const_nhds (x:=c)))).eventually
    (gt_mem_nhds d)] with i u z
  rw [← dist_eq_norm,dist_comm] at u
  exact (dist_triangle (f i) (A i) c).trans_lt ((add_le_add_left u _).trans_lt z)

lemma Aligned.root (p : Aligned φ G l U X₀ x₀ c) (h : Model l r n F ψ R₀)
    (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (y : Choice.Converges φ (firstVolume l G) χ) :
    Tendsto (fun i => √(Freeze.square (beta 1 (G i).a) l 2 (U i) (X₀ i) 0)) φ
      (𝓝 √(c * conj c * Choice.reflection χ x₀ x₀).re) :=
  ((Complex.continuous_re.tendsto _).comp (p.start p h v y)).sqrt

#print axioms horizontal
#print axioms by_approximation
#print axioms Aligned.root

end YMCS.Marked.InfiniteBox.Frozen
