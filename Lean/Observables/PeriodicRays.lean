import PeriodicPositions

/-!
# Independent spatial divergence and arbitrary interleaving of finite and infinite times
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Filter
open scoped Topology ComplexConjugate Classical ComplexOrder NNReal InnerProductSpace
namespace YMCS.Marked.InfiniteBox.Periodic
open Torus Torus.Bridge Torus.Rigid
open Discrete
open Corner.Clover (Growing Tracks recordAt)
open Choice (Converges mixture Probability Tests sumAt character)
open Selected (Model)
open Multiples (Sectors)
variable {α β : Type*} {φ : Filter α} {η : α → Filter β} {G : α → Mesh 1}
variable {r s n m l : ℕ} {a : Plan m} {D : Period} {u : Period}
variable {O : α → Observation 1 m} {Y : α → Locations m} {D₀ : α → Period}
variable {p : Fin m → Label} {ξ : Locations m}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : CommonTime.Flow E} {ψ : StateWord → E} {R₀ : E →L[ℂ] E →L[ℂ] E}
variable {h : Model l r n F ψ R₀} {S : Sectors F ψ R₀ n} {q : Fin n → ℝ}
variable {A : α → StateWord → ℂ} {C : β → StateWord → ℂ} {f : α → ℂ} {g : β → ℂ}
variable {V : Ultrafilter α} {W : Ultrafilter β}
variable {χ : StateWord → ℂ} {x : StateWord} {R : Fin m → StateWord}

open Torus.ObservationGrid (cell)
variable {B : α → Cylinder.Base} {τ : α → Option ℝ}

def Ends (φ : Filter α) (B : α → Cylinder.Base) (τ : α → Option ℝ) :=
  Tendsto (fun i => (B i).x) φ atTop ∧ Tendsto (fun i => (B i).y) φ atTop ∧
    ∀ R : ℝ, ∀ᶠ i in φ, Choice.long R (τ i)

def stopAt : Option ℝ → Filter ℝ
  | none => atTop
  | some t => pure t

def ray (τ : α → Option ℝ) (i : α) := (stopAt (τ i)).map (fun t => (i,t))

def periodsAt (B : α → Cylinder.Base) (w : α × ℝ) := cell w.2 (B w.1).x (B w.1).y

lemma live (τ : α → Option ℝ) (i : α) : (ray τ i).NeBot := by
  rw [ray,map_neBot_iff]
  cases τ i <;> simp only [stopAt] <;> infer_instance

lemma ray_first (φ : Filter α) (τ : α → Option ℝ) : Tendsto Prod.fst (φ.bind (ray τ)) φ := by
  refine tendsto_def.mpr fun V a => ?_
  change ∀ᶠ w in φ.bind (ray τ), w.1 ∈ V
  rw [eventually_bind]
  filter_upwards [a] with i w
  exact eventually_map.mpr (.of_forall fun _ => w)

lemma Ends.escape (b : Ends φ B τ) : Escape (φ.bind (ray τ)) (periodsAt B) := by
  intro k
  fin_cases k
  · exact b.1.comp (ray_first φ τ)
  · exact b.2.1.comp (ray_first φ τ)
  refine tendsto_atTop.mpr fun R => eventually_bind.mpr ?_
  filter_upwards [b.2.2 R] with i a
  change ∀ᶠ z in ray τ i, R ≤ z.2
  rw [ray,eventually_map]
  cases v : τ i with
  | none => exact eventually_ge_atTop R
  | some t =>
    rw [v] at a
    exact eventually_pure.mpr a

lemma ray_tends (l : ℕ) (B : α → Cylinder.Base) (τ : α → Option ℝ)
    (A : α → Plan m) (i : α) (c : Cylinder.Separated (B i).x (B i).y (A i)) :
    Tendsto (fun w => physical l (A w.1) (periodsAt B w)) (ray τ i)
      (𝓝 (Choice.atTime l (B i) (A i) (τ i))) := by
  rw [ray,tendsto_map'_iff]
  simp only [Function.comp_def,periodsAt]
  cases τ i with
  | none => exact Cylinder.tends l (B i).px (B i).py c
  | some t => exact tendsto_pure_nhds (Cylinder.torus l (B i).x (B i).y (A i)) t

#print axioms live
#print axioms ray_first
#print axioms Ends.escape
#print axioms ray_tends

end YMCS.Marked.InfiniteBox.Periodic
