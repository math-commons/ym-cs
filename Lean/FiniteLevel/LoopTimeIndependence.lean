import LoopTimeContact
/-!
# Changing every integer representative while preserving each coincident group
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

lemma adjust (d : G.Grows f) (l : ℕ) (a : G.Tracks f p w) (b : G.Tracks f q w)
    (m : Tape ℝ) (s : ∀ x ∈ m, x ∈ w)
    (h : ∀ x ∈ w, x ∉ m → ∀ j, q j x.1 = p j x.1) :
    Tendsto (fun j => G.sample l q w j - G.sample l p w j) f (𝓝 0) := by
  induction m generalizing p with
  | nil =>
    have e (j) : retime (q j) w = retime (p j) w :=
      retime_congr fun x g => h x g (by simp) j
    simp only [sample,e,sub_self]
    exact tendsto_const_nhds
  | cons x m ih =>
    refine clock_triangle l (contact_motion d l a b (s x List.mem_cons_self))
      (ih (a.replace b x.1) (fun y g => s y (List.mem_cons_of_mem _ g)) ?_)
    intro y g r j
    by_cases k : y.1 = x.1
    · rw [replace,if_pos k]
    rw [replace,if_neg k]
    exact h y g (fun t => (List.mem_cons.mp t).elim (fun e => k (congrArg Prod.fst e)) r) j

theorem clocks (d : G.Grows f) (l : ℕ) (a : G.Tracks f p w) (b : G.Tracks f q w) :
    Tendsto (fun j => G.sample l q w j - G.sample l p w j) f (𝓝 0) :=
  adjust d l a b w (fun _ e => e) (fun _ e h => (h e).elim)

theorem Tracks.same (d : G.Grows f) (l : ℕ) (a : G.Tracks f p w)
    {v : ℂ} (c : Tendsto (G.thermal l w) f (𝓝 v)) :
    Tendsto (G.sample l p w) f (𝓝 v) := by
  have t := (clocks d l (d.tracks w) a).add c
  simpa only [thermal,sub_add_cancel,zero_add] using t

theorem Tracks.equivalent (d : G.Grows f) (l : ℕ) (a : G.Tracks f p w) {v : ℂ} :
    Tendsto (G.sample l p w) f (𝓝 v) ↔ Tendsto (G.thermal l w) f (𝓝 v) := by
  refine ⟨fun c => ?_,a.same d l⟩
  simpa only [thermal,sub_add_cancel,zero_add] using (clocks d l a (d.tracks w)).add c

lemma thermal_along (G : Grid I) {J : Type} (φ : J → I) (l : ℕ) (w : Tape ℝ) :
    (G.along φ).thermal l w = G.thermal l w ∘ φ := rfl

lemma thermal_le (d : G.Grows f) (l : ℕ) :
    ∀ᶠ j in f, ∀ w, ‖G.thermal l w j‖ ≤ 1 :=
  d.even.mono fun _ e _ => moment_le _ _ _ e _

end Grid

#print axioms Grid.adjust
#print axioms Grid.clocks
#print axioms Grid.Tracks.same
#print axioms Grid.Tracks.equivalent
#print axioms Grid.thermal_along
#print axioms Grid.thermal_le

end YMCS.Torus.WilsonLoop.Time
