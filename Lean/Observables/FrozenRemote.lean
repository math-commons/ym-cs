import FrozenTime

/-!
# A uniform lattice rate transfers stationary correlations through refinement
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

lemma exp_fades {σ : ℝ} (s : 0 < σ) (A B : ℝ) :
    Tendsto (fun j : ℕ => Real.exp (-(σ * j)) * A * B) atTop (𝓝 0) := by
  have d := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop s)
  simpa [Function.comp_def] using (d.mul_const A).mul_const B

theorem Aligned.remote (p : Aligned φ G l U X₀ x₀ c) (p' : Aligned φ G l U X₁ y₀ b)
    (h : Model l r n F ψ R₀) (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (a : Probability q) (y : Choice.Converges φ (firstVolume l G) (mixture h.S q)) :
    Tendsto (fun i => remoteValue (beta 1 (G i).a) l 2 (U i) (X₀ i) (X₁ i)) φ
      (𝓝 (c * conj b * h.limit q x₀ y₀)) := by
  obtain ⟨_,σ,δ,_,_,s,d,e⟩ := Freeze.physical h.scalar
  let A := √(c * conj c * Choice.reflection (mixture h.S q) x₀ x₀).re
  let B := √(b * conj b * Choice.reflection (mixture h.S q) y₀ y₀).re
  refine by_approximation ((horizontal h a x₀ y₀).const_mul (c * conj b)) (exp_fades s A B) ?_
  filter_upwards [eventually_gt_atTop 0] with j g
  let N := Stress.ticks (fun i => (G i).a) j
  have t : Tendsto (fun i => (G i).a * (N i:ℝ)) φ (𝓝 (j:ℝ)) :=
    Stress.ticks_limit (fun i => (G i).pos) v (by positivity)
  have u := p.pair p' h v y (S₀:=N) (τ:=j) (by simpa using t)
  refine ⟨_,_,u,(((Real.continuous_exp.tendsto _).comp (t.const_mul σ).neg).mul (p.root h v y)).mul (p'.root h v y),?_⟩
  filter_upwards [p.within,p'.within,v.eventually (gt_mem_nhds d)] with i a₁ a₂ i₀
  have z := (e _ i₀).2.2 2 _ _ _ a₁ a₂ (N i)
  rw [neg_mul,mul_assoc σ] at z
  exact z

#print axioms exp_fades
#print axioms Aligned.remote

end YMCS.Marked.InfiniteBox.Frozen
