import PackPolynomial
/-!
# A bound on the sum of reflected norms for any finite family of continuous probes
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.FiniteLevel.Packing
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange Padding
open scoped Matrix.Norms.Frobenius
variable {N : Shape} {a b j r s l n m t u v : ℕ} {β : ℝ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}


omit [Fintype S] in
lemma represent {A : Type} [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A]
    [BorelSpace A] (f : S → A → ℂ) (c : ∀ i, Continuous (f i)) :
    ∃ (g : S → Fin 3 → Mask A) (z : S → Fin 3 → ℂ), f = fun i => mixture (g i) (z i) := by
  have h (i : S) : ∃ (g : Fin 3 → Mask A) (z : Fin 3 → ℂ), f i = mixture g z := by
    obtain ⟨B,H⟩ := isCompact_univ.exists_bound_of_continuousOn (c i).continuousOn
    have u : 0 < max B 1 := one_pos.trans_le (le_max_right _ _)
    exact separate u (c i).measurable fun x => (H x (Set.mem_univ _)).trans (le_max_left _ _)
  choose g z t using h
  exact ⟨g,z,funext t⟩

set_option maxHeartbeats 1000000 in
theorem signed (p : 0 ≤ β) (l a b : ℕ)
    (e : u = s+1+r) (d : v = u+1+t)
    (f : S → Port a b r → ℂ) (c : ∀ i, Continuous (f i)) :
    let V := readings a b r (density β l) f
    let W := readings a b v (density β l) (place e d f)
    totalDiag W ^ 2 ≤ mass β l a b t t * mass β l a b s s * crossCost V W := by
  have m (i) : Tendsto (fun j => (total (rect a b i i) β j l).re) atTop
      (𝓝 (mass β l a b i i)) := (Complex.continuous_re.tendsto _).comp (charge_limit p _ _)
  have q := readings_limit p l c
  have h := readings_limit p l (place_cont e d c)
  have y := (diag_cont (S:=S)).continuousAt.tendsto.comp h
  have x := (cost_cont (S:=S)).continuousAt.tendsto.comp (q.prodMk_nhds h)
  apply le_of_tendsto_of_tendsto (y.pow 2) (((m t).mul (m s)).mul x)
  obtain ⟨g,z,w⟩ := represent f c
  rw [w]
  exact .of_forall fun j => approx p j l a b e d g z

#print axioms represent
#print axioms signed
end YMCS.Marked.FiniteLevel.Packing
