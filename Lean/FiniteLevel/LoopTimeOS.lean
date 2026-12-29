import LoopTimeHistory
/-!
# Reflection-positive limits of the unrestricted signed regulator at any fixed natural level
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

variable [f.NeBot] {ι : Type} [Fintype ι]

lemma closed_form {A : I → ι → ι → ℂ} {D : ι → ι → ℂ}
    (p : ∀ᶠ j in f, LinkRP.formPositive (A j))
    (h : ∀ x y, Tendsto (fun j => A j x y) f (𝓝 (D x y))) : LinkRP.formPositive D := by
  intro z
  exact ge_of_tendsto (tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _
    fun j _ => (h i j).const_mul (z i * conj (z j)))) (p.mono fun _ e => e z)

theorem HasLimit.positive (a : G.HasLimit f l S) (W : ι → History) :
    LinkRP.formPositive (fun i j => overlap S (W j) (W i)) := by
  let U := fun k i => retime (G.symClock k) (W i).word
  have v : ∀ᶠ k in f, ∀ i, Front (G.box k) (U k i) :=
    eventually_all.mpr fun i => a.grows.front (W i).forward
  refine closed_form (A:=fun k i j => pair (G.beta k) l (G.loops k) (U k j) (U k i))
    ?_ (fun i j => a.kernel _ _)
  filter_upwards [a.grows.even,a.grows.thermal,v] with k d b h
  exact site_form _ _ d b _ h

theorem HasLimit.contract (a : G.HasLimit f l S) (p : ℕ) (W : ι → History) :
    LinkRP.formPositive (fun i j =>
      overlap S (W j) (W i) - overlap S (History.mark p (W j)) (History.mark p (W i))) := by
  let U := fun k i => retime (G.symClock k) (W i).word
  have v : ∀ᶠ k in f, ∀ i, Front (G.box k) (U k i) :=
    eventually_all.mpr fun i => a.grows.front (W i).forward
  refine closed_form (A:=fun k i j => pair (G.beta k) l (G.loops k) (U k j) (U k i) -
      pair (G.beta k) l (G.loops k) (put p (U k j)) (put p (U k i)))
    ?_ (fun i j => (a.kernel (W j).word (W i).word).sub (a.insert p _ _))
  filter_upwards [a.grows.even,a.grows.thermal,v] with k d b h
  exact put_form _ _ d b _ h p

theorem HasLimit.euclidean (a : G.HasLimit f l S) : Euclidean S :=
  ⟨a.bound,a.one,a.perm,a.stationary,a.continuous_at,
    fun {_ _} => a.positive,fun p {_ _} => a.contract p⟩

theorem subsequence {G : Grid ℕ} (d : G.Grows atTop) (l : ℕ) :
    ∃ (φ : ℕ → ℕ) (S : Data) (P : ProbabilityMeasure TraceBox),
      Converges G.beta l G.loops φ P ∧ Euclidean S ∧
      ∀ (w : Tape ℝ) (p : ℕ → ℝ → ℤ), (G.along φ).Tracks atTop p w →
        Tendsto ((G.along φ).sample l p w) atTop (𝓝 (S w)) := by
  obtain ⟨φ,S,P,h,t⟩ := compact d l
  exact ⟨φ,S,P,h,t.euclidean,fun _ _ e => t.sample e⟩

end Grid

#print axioms Grid.closed_form
#print axioms Grid.HasLimit.positive
#print axioms Grid.HasLimit.contract
#print axioms Grid.HasLimit.euclidean
#print axioms Grid.subsequence

end YMCS.Torus.WilsonLoop.Time
