import LoopTimeSplitDates
/-!
# Uniform convergence on compact sets of independent physical dates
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

variable {α : Type} [TopologicalSpace α] [SequentialSpace α] [f.NeBot]

theorem HasLimit.varying (a : G.HasLimit f l S) (c : NoJump S)
    {P : Family α} (p : ∀ z ∈ P, Continuous z.1) :
    TendstoLocallyUniformly (fun j x => G.thermal l (realize P x) j)
      (fun x => S (realize P x)) f := by
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro x
  have h : (G.along Prod.fst).HasLimit (f ×ˢ 𝓝 x) l S := a.along tendsto_fst
  have k : Lawful P Prod.snd x (f ×ˢ 𝓝 x) :=
    fun z u => (p z u).continuousAt.tendsto.comp tendsto_snd
  have t := moving h.grows (h.robust c) k
  have d := ((a.robust c).continuous a p).continuousAt (x := x)
  exact ((d.tendsto.comp tendsto_snd).prodMk_nhds t).mono_right (nhds_le_uniformity _)

theorem HasLimit.uniform (a : G.HasLimit f l S) (c : NoJump S)
    {P : Family α} (p : ∀ z ∈ P, Continuous z.1) {K : Set α} (b : IsCompact K) :
    TendstoUniformlyOn (fun j x => G.thermal l (realize P x) j)
      (fun x => S (realize P x)) f K :=
  (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact b).mp
    (a.varying c p).tendstoLocallyUniformlyOn

def dated {n : ℕ} (labels : Fin n → ℕ) (t : Fin n → ℝ) :=
  List.ofFn fun i => (t i,labels i)

theorem HasLimit.independent (a : G.HasLimit f l S) (c : NoJump S)
    {n : ℕ} (labels : Fin n → ℕ) {K : Set (Fin n → ℝ)} (b : IsCompact K) :
    TendstoUniformlyOn (fun j t => G.thermal l (dated labels t) j)
      (fun t => S (dated labels t)) f K := by
  let P : Family (Fin n → ℝ) := List.ofFn fun i => (fun t => t i,labels i)
  have p (z) (u : z ∈ P) : Continuous z.1 := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp u
    exact continuous_apply i
  simpa only [realize,retime,P,List.map_ofFn,Function.comp_def,dated] using a.uniform c p b

end Grid

#print axioms Grid.HasLimit.varying
#print axioms Grid.HasLimit.uniform
#print axioms Grid.HasLimit.independent

end YMCS.Torus.WilsonLoop.Time
