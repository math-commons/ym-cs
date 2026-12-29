import LoopTimeSynchronize
/-!
# Arbitrary lattice representatives for each occurrence, including split coincidences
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

def Robust (G : Grid I) (f : Filter I) (l : ℕ) (S : Data) : Prop :=
  ∀ L : Script I, G.Fits f L →
    Tendsto (fun j => moment (G.beta j) l (G.loops j) (perform L j)) f (𝓝 (S (target L)))

lemma ordered_permutation (L : Script I) (j : I) :
    ∃ W ∈ L.permutations.toFinset, InOrder W j := by
  let r := fun x y : Clock I × ℕ => decide (x.1.2 j ≤ y.1.2 j)
  have a (x y z) : r x y → r y z → r x z := by
    simp only [r,decide_eq_true_eq]
    exact le_trans
  have b (x y) : (r x y || r y x) = true := by simp [r,le_total]
  exact ⟨_,List.mem_toFinset.mpr (List.mem_permutations.mpr (L.mergeSort_perm r)),
    (List.pairwise_mergeSort a b L).imp fun h => of_decide_eq_true h⟩

lemma perform_perm (G : Grid I) (l : ℕ) (j : I) {L W : Script I} (h : W.Perm L) :
    moment (G.beta j) l (G.loops j) (perform W j) =
    moment (G.beta j) l (G.loops j) (perform L j) := by
  unfold moment perform
  exact congrArg (expectation _ _) (funext fun U =>
    List.Perm.prod_eq (((h.map _).map _).map _))

lemma HasLimit.restrict {g : Filter I} (a : G.HasLimit f l S) (e : g ≤ f) :
    G.HasLimit g l S :=
  ⟨⟨a.grows.even.filter_mono e,a.grows.thermal.filter_mono e,a.grows.pos.filter_mono e,
    a.grows.fine.mono_left e,a.grows.long.mono_left e⟩,fun _ => (a.all _).mono_left e⟩

theorem HasLimit.robust [f.NeBot] (a : G.HasLimit f l S) (c : NoJump S) : G.Robust f l S := by
  intro L p
  rw [Metric.tendsto_nhds]
  intro ε b
  by_contra! q
  let bad := fun j => ε ≤ dist (moment (G.beta j) l (G.loops j) (perform L j)) (S (target L))
  have u : ∃ᶠ j in f, ∃ W ∈ L.permutations.toFinset, InOrder W j ∧ bad j := by
    refine q.mono fun j t => ?_
    obtain ⟨W,x,e⟩ := ordered_permutation L j
    exact ⟨W,x,e,t⟩
  obtain ⟨W,x,e⟩ := (frequently_exists_finset _).mp u
  have h := List.mem_permutations.mp (List.mem_toFinset.mp x)
  let g := f ⊓ 𝓟 {j | InOrder W j ∧ bad j}
  have k : g ≤ f := inf_le_left
  haveI : g.NeBot := frequently_iff_neBot.mp e
  have w : ∀ᶠ j in g, InOrder W j ∧ bad j :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ z => z)
  have m : G.Fits g W := fun z t => Tendsto.mono_left (p z (h.mem_iff.mp t)) k
  have t := ordered_limit (a.restrict k) c W m (w.mono fun _ z => z.1)
  have j₁ : S (target W) = S (target L) := a.perm (h.map _)
  rw [j₁] at t
  obtain ⟨j,s,_,d⟩ := ((Metric.tendsto_nhds.mp t ε b).and w).exists
  rw [perform_perm G l j h] at s
  exact s.not_ge d

end Grid

#print axioms Grid.ordered_permutation
#print axioms Grid.perform_perm
#print axioms Grid.HasLimit.restrict
#print axioms Grid.HasLimit.robust

end YMCS.Torus.WilsonLoop.Time
