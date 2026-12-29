import ColoredPowers
/-!
# No loss in a fixed sector
Each tag has at most its limiting mass by nonnegativity. The total mass
is fixed by the ordinary Wilson heat sum, forcing equality in every tag.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Partition
open ShortTrace
variable {q : ℕ} {Z X : ℕ → ℝ} {A : Fin q → ℕ → ℝ} 
  {W : ℕ → ℕ → ℝ} {L : ℕ → ℕ → Fin q} {T : ℕ → Fin q}
  {V : ℕ → Fin q → ℕ → ℝ}

lemma cell_le {n : ℕ} (p : 0 < n) (h : Padded Z X) (s : Fin q)
    (a : ∀ i, Tagged (V i) (W i) (L i))
    (l : ∀ j, Tendsto (fun i => W i j) atTop (𝓝 (X j)))
    (u : ∀ j, ∀ᶠ i in atTop, L i j = T j)
    (v : Tendsto (fun i => V i s n) atTop (𝓝 (A s n))) :
    cellSum T X s n ≤ A s n := by
  have t := cell_summable T s (h.2.2 n p).summable
  apply le_of_tendsto' t.hasSum.tendsto_sum_nat
  intro d
  have r (j : ℕ) : Tendsto (fun i => if L i j = s then W i j ^ n else 0) atTop
      (𝓝 (if T j = s then X j ^ n else 0)) := by
    have m : Tendsto (fun i => if T j = s then W i j ^ n else 0) atTop
        (𝓝 (if T j = s then X j ^ n else 0)) := by
      by_cases e : T j = s
      · simpa only [if_pos e] using (l j).pow n
      simp only [if_neg e]
      exact tendsto_const_nhds
    exact m.congr' ((u j).mono fun i e => by simp only [e])
  refine le_of_tendsto_of_tendsto' (tendsto_finsetSum _ (fun j _ => r j)) v fun i => ?_
  rw [← (a i).detail s n p]
  refine (cell_summable (L i) s ((a i).sort.2.2 n p).summable).sum_le_tsum _ ?_
  intro j _
  split
  · exact pow_nonneg ((a i).sort.1 _) _
  exact le_rfl

lemma all_cells (h : Padded (fun n => ∑ s, A s n) X)
    (p : ∀ s n, 0 < n → cellSum T X s n ≤ A s n) : Tagged A X T := by
  refine ⟨h,fun s n f => ?_⟩
  apply (p s n f).antisymm
  by_contra! e
  have g := sum_lt_sum (s:=univ) (fun i _ => p i n f) ⟨s,mem_univ s,e⟩
  exact (cell_total T h f).not_lt g

theorem select_color (h : Padded (fun n => ∑ s, A s n) X)
    (a : ∀ i, Tagged (V i) (W i) (L i))
    (v : ∀ s n, 0 < n → Tendsto (fun i => V i s n) atTop (𝓝 (A s n))) :
    ∃ T, Tagged A X T := by
  let G := fun i n => ∑ s, V i s n
  have b (n : ℕ) (p : 0 < n) : Tendsto (fun i => G i n) atTop (𝓝 (∑ s, A s n)) :=
    tendsto_finsetSum _ (fun s _ => v s n p)
  obtain ⟨C,y⟩ := (b 1 one_pos).bddAbove_range
  have k (i : ℕ) : G i 1 ≤ C := y (Set.mem_range_self i)
  have z (i : ℕ) : Padded (G i) (W i) := (a i).sort
  obtain ⟨Y,g,w,φ,m,e⟩ := Stress.ordered_select z k
  have c : AfterTwo (fun n => ∑ s, A s n) Y :=
    ⟨g,w,fun n p => Stress.moment_pass z k m e p (b n (by omega))⟩
  have d := c.unique (of_padded h)
  subst Y
  obtain ⟨T,ψ,o,t⟩ := CompactSpace.tendsto_subseq (fun i => L (φ i))
  have f := m.tendsto_atTop.comp o.tendsto_atTop
  refine ⟨T,all_cells h ?_⟩
  intro s n u
  exact cell_le u h s (fun i => a (φ (ψ i))) (fun j => (e j).comp o.tendsto_atTop)
    (fun j => (tendsto_pi_nhds.mp t j).eventually (show ∀ᶠ x in 𝓝 (T j), x = T j by simp [nhds_discrete]))
    ((v s n u).comp f)

theorem from_moments [NeZero q] (a : ∀ s, Moments (A s))
    (h : Padded (fun n => ∑ s, A s n) X) : ∃ T, Tagged A X T := by
  choose w b v using a
  let G := fun i s => w s i
  choose W L z using fun i => sort_colors (A:=G i) (fun s => b s i)
  exact select_color h z v

end Partition

#print axioms Partition.cell_le
#print axioms Partition.all_cells
#print axioms Partition.select_color
#print axioms Partition.from_moments

end FiveBox
end YMCS.Marked.FiniteLevel
