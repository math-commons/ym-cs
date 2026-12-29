import LoopTimeCollision
/-!
# Moving physical time arguments along a single chosen subsequence
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Grid
variable {I : Type} {G : Grid I} {f : Filter I} {u v w : Tape ℝ}
variable {p q : I → ℝ → ℤ} {z r : I → ℤ} {t : ℝ}
variable {l : ℕ} {S : Data}

open scoped NNReal InnerProductSpace
open UnitTime

variable {α : Type}

abbrev Family (α : Type) := Tape (α → ℝ)
def realize (P : Family α) (y : α) := retime (fun g => g y) P

def Lawful (P : Family α) (u : I → α) (x : α) (f : Filter I) : Prop :=
  ∀ z ∈ P, Tendsto (fun j => z.1 (u j)) f (𝓝 (z.1 x))

def program (G : Grid I) (P : Family α) (u : I → α) (x : α) :=
  retime (fun g => (g x,fun j => G.round j (g (u j)))) P

lemma perform_program (G : Grid I) (P : Family α) (u : I → α) (x : α) (j : I) :
    perform (G.program P u x) j = retime (G.round j) (realize P (u j)) := by
  simp only [perform,program,realize,retime_retime]

lemma target_program (G : Grid I) (P : Family α) (u : I → α) (x : α) :
    target (G.program P u x) = realize P x := by
  rw [target,program,retime_retime,realize]

lemma Grows.program_fits (a : G.Grows f) {P : Family α} {u : I → α} {x : α}
    (c : Lawful P u x f) : G.Fits f (G.program P u x) := by
  intro y h
  obtain ⟨z,e,rfl⟩ := List.mem_map.mp h
  exact a.rounded _ (c z e)

theorem moving (a : G.Grows f) (b : G.Robust f l S)
    {P : Family α} {u : I → α} {x : α} (c : Lawful P u x f) :
    Tendsto (fun j => G.thermal l (realize P (u j)) j) f (𝓝 (S (realize P x))) := by
  have h := b _ (a.program_fits c)
  simp only [perform_program,target_program] at h
  exact h

lemma Grows.slow (a : G.Grows f) {Pred : I → ℕ → Prop}
    (h : ∀ n, ∀ᶠ j in f, Pred j n) :
    ∃ r : I → ℕ, Tendsto r f atTop ∧ ∀ᶠ j in f, Pred j (r j) := by
  let u := fun j => if 0 < G.mesh j then G.mesh j else 1
  have p (j) : 0 < u j := by unfold u; split <;> positivity
  have k : Tendsto u f (𝓝 0) := a.fine.congr' (a.pos.mono fun _ d => (if_pos d).symm)
  exact SlowModes.select_slowly p k h

lemma HasLimit.diagonal (a : G.HasLimit f l S) (Y : ℕ → Tape ℝ) :
    ∃ r : I → ℕ, Tendsto r f atTop ∧
      Tendsto (fun j => dist (G.thermal l (Y (r j)) j) (S (Y (r j)))) f (𝓝 0) := by
  have d (n : ℕ) : ∀ᶠ j in f, dist (G.thermal l (Y n) j) (S (Y n)) < 1/((n:ℝ)+1) :=
    Metric.tendsto_nhds.mp (a.all _) _ (by positivity)
  obtain ⟨r,b,e⟩ := a.grows.slow d
  exact ⟨r,b,squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (e.mono fun _ h => h.le) (tendsto_one_div_add_atTop_nhds_zero_nat.comp b)⟩

end Grid

#print axioms Grid.perform_program
#print axioms Grid.target_program
#print axioms Grid.Grows.program_fits
#print axioms Grid.moving
#print axioms Grid.Grows.slow
#print axioms Grid.HasLimit.diagonal

end YMCS.Torus.WilsonLoop.Time
