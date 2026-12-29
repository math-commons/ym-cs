import SeamCriterion
/-!
# A single subsequence of all discrete sector data
At one lattice spacing let the approximation degree tend to infinity.
Only ordinary unshifted sums must converge along the full sequence.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Momentum
open ShortTrace

def induced (A : Sectors) : Shifts := fun t x y m => wave (A x y) t m

structure Approximates (F : Logs) (A : ℕ → Sectors) : Prop where
  pieces : ∀ n x y, 0 < x → 0 < y → Even x → ∀ s, PositiveSum (A n x y s)
  total : ∀ t x y, 0 < t → 0 < x → 0 < y → Even x →
    Tendsto (fun n => ∑ s, A n x y s t) atTop (𝓝 (primed F (t,x,y)))

def Selects (A : ℕ → Sectors) (φ : ℕ → ℕ) (V : Sectors) :=
  ∀ t x y, 0 < t → 0 < x → 0 < y → Even x →
    ∀ s, Tendsto (fun n => A (φ n) x y s t) atTop (𝓝 (V x y s t))

variable {F : Logs} {A : ℕ → Sectors} {φ : ℕ → ℕ} {V : Sectors}
    {x y t : ℕ}

lemma value_nn {Z : ℕ → ℝ} (p : PositiveSum Z) (a : 0 < t) : 0 ≤ Z t := by
  obtain ⟨I,f,w,b,d⟩ := p
  rw [d t a]
  exact sum_nonneg (fun i _ => pow_nonneg (b i) _)

abbrev Coord := Σ x : ℕ, ℕ × Fin x × ℕ

theorem Approximates.select (h : Approximates F A) :
    ∃ φ, StrictMono φ ∧ ∃ V, Selects A φ V := by
  let C : ℕ → Coord → ℝ := fun n z =>
    if 0 < z.1 ∧ 0 < z.2.1 ∧ Even z.1 ∧ 0 < z.2.2.2 then
      A n z.1 z.2.1 z.2.2.1 z.2.2.2 else 0
  have b (z : Coord) : ∃ R : ℝ, ∀ n, C n z ∈ Set.Icc 0 R := by
    obtain ⟨x,y,s,t⟩ := z
    by_cases p : 0 < x ∧ 0 < y ∧ Even x ∧ 0 < t
    · obtain ⟨R,w⟩ := (h.total t x y p.2.2.2 p.1 p.2.1 p.2.2.1).bddAbove_range
      refine ⟨R,fun n => ?_⟩
      have a (j : Fin x) (_ : j ∈ univ) :=
        value_nn (h.pieces n x y p.1 p.2.1 p.2.2.1 j) p.2.2.2
      simp only [C,if_pos p]
      exact ⟨a s (mem_univ s),(single_le_sum a (mem_univ s)).trans (w ⟨n,rfl⟩)⟩
    exact ⟨0,fun n => by simp [C,p]⟩
  choose R r using b
  have u : IsCompact {f : Coord → ℝ | ∀ z, f z ∈ Set.Icc 0 (R z)} :=
    isCompact_pi_infinite (s:=fun z => Set.Icc 0 (R z)) (fun _ => isCompact_Icc)
  obtain ⟨a,_,ψ,l,d⟩ := u.tendsto_subseq (x:=C) (fun n z => r z n)
  refine ⟨ψ,l,fun x y s t => a ⟨x,y,s,t⟩,?_⟩
  intro t x y p q v e s
  simpa [C,p,q,v,e,Function.comp_def] using tendsto_pi_nhds.mp d ⟨x,y,s,t⟩

lemma Selects.resolution (b : Selects A φ V) (m : StrictMono φ)
    (h : Approximates F A) : Resolution F (induced V) V := by
  refine ⟨?_,?_,fun _ _ _ _ _ _ _ _ => rfl⟩
  · intro x y p q v s
    exact ⟨fun n => A (φ n) x y s,fun n => h.pieces (φ n) x y p q v s,
      fun t a => b t x y a p q v s⟩
  intro t x y a p q v
  exact tendsto_nhds_unique (tendsto_finsetSum univ (fun s _ => b t x y a p q v s))
    ((h.total t x y a p q v).comp m.tendsto_atTop)

lemma Selects.waves (b : Selects A φ V) (p : 0 < t) (q : 0 < x)
    (r : 0 < y) (v : Even x) (m : ℤ) :
    Tendsto (fun n => induced (A (φ n)) t x y m) atTop (𝓝 (induced V t x y m)) := by
  refine tendsto_finsetSum (f:=fun (s : Fin x) n => (A (φ n) x y s t:ℂ) * angle x (s.val*m))
    (a:=fun s => (V x y s t:ℂ) * angle x (s.val*m)) univ (fun s _ => ?_)
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (b t x y p q r v s)).mul_const _

end Momentum

#print axioms Momentum.value_nn
#print axioms Momentum.Approximates.select
#print axioms Momentum.Selects.resolution
#print axioms Momentum.Selects.waves

end FiveBox
end YMCS.Marked.FiniteLevel
