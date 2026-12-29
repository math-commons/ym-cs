import RateMarked

/-!
# Sector weights form a regular family of finite power sums
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical NNReal ComplexConjugate
namespace YMCS.Marked.Corner.Clover.Rate
open Five.Exterior.Counts.Crossover (Peer Scale bases bases_pos curve series volumeAt Least
  recover_finite monoSum monoSum_eq spectrumSet monoSum_curve multiplicity)
open InfiniteBox
open InfiniteBox.Choice (Probability mixture character)
open InfiniteBox.Selected (Model)
open InfiniteBox.Multiples (Sectors)
open Torus Torus.ShortTrace Torus.ObservationGrid
variable {l d n m k s t : ℕ} {x y z σ : ℝ} {i j : Fin m} {a b : Fin m → ℝ}
variable {α : Type} {φ : Filter α} {V : Ultrafilter α} {G H : α → Mesh 1}
variable {L T U : α → ℕ} {S₀ : Finset ℝ} {c : ℝ → ℝ}

open Five.Exterior.Counts.Crossover (longer)
variable {f : Mesh 1 → ℝ}

variable {G₁ H₁ : α → Mesh 1} {L₁ T₁ : α → ℕ}
variable {p q : ℝ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : CommonTime.Flow E} {ψ : StateWord → E} {R₀ : E →L[ℂ] E →L[ℂ] E}
variable {r : ℕ} {h : Model l r n F ψ R₀} {p₀ i₀ : Fin n} {R : Fin n → StateWord}
open Periodic (RealTest regulator)
variable {D : RealTest h.S p₀ R} {q₀ : Fin n → ℝ}
variable {A₀ : Fin d → ℝ≥0} {C₀ : Fin n → ℝ → ℝ}

lemma allocated_row (g : Family V G l L d σ A₀) (w : Allocation V G h A₀ k q₀ C₀)
    (u : Least l d) (D : RealTest h.S p₀ R) (i : Fin n)
    (v : d * h.S.weight i = (m:ℝ)) :
    ∃ a : Fin m → ℝ, Row V G (measure D i) a := by
  have p (x) (b : x ∈ levels A₀) : x ∈ Set.Icc (0:ℝ) 1 := by
    rcases mem_insert.mp b with rfl|e
    · exact ⟨le_rfl,zero_le_one⟩
    exact ⟨(bases_pos _ _ e).le,base_le_one g.list x e⟩
  obtain ⟨a,t,y⟩ := arrange p (Frozen.integer_table g w u i) ((w.rows i).trans v)
  refine ⟨a,t,?_⟩
  intro L H z s b
  obtain ⟨x,r⟩ := sector_price g (w.accounts _ g.scale) D i s b
  refine ⟨x,?_⟩
  rw [y (fun j => j^z),levels,sum_insert (zero_absent _),Real.zero_rpow x.ne',mul_zero,zero_add]
  exact r

theorem regular (V : Ultrafilter α) (u : Least l d) (D : RealTest h.S p₀ R) (i : Fin n)
    (v : d * h.S.weight i = (m:ℝ)) : Regular V (measure D i) m := by
  refine ⟨?_,fun g w e p x y => measure_ordered g w e p x y⟩
  intro G L a
  obtain ⟨_,p⟩ := u.domain
  obtain ⟨_,g⟩ := Family.build a p
  obtain ⟨_,_,_,_,y⟩ := refine_law h a.spacing u (V₀:=V) le_rfl
  obtain ⟨_,b⟩ := g.allocate h y.rank y.prob y.frozen
  exact allocated_row g b u D i v

#print axioms allocated_row
#print axioms regular

end YMCS.Marked.Corner.Clover.Rate
