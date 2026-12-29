import LateVisible
import LateRestore

/-!
# Equivalence of clustering and a unique observable vacuum under a gap
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}
open LimitRank (Fast pref Uniform)
variable {sp : Spectrum (Stress.rect Z₀)} {κ η δ ε γ M ρ σ : ℝ} {i : ℕ}
variable {ι : Type*} {J : Filter ι} {B₀ : ι → Base} {times : ι → ℝ} {N₀ : ι → ℕ}
open scoped NNReal InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ψ : StateWord → E} {F : CommonTime.Flow E}
open CommonTime (Gap excited)

theorem fades_of_gap (t : InfiniteBox.Theory l F ψ) (v : 0 < μ) (q : Gap F μ)
    (p : InfiniteBox.UniqueVacuum F ψ) : Fades l := by
  intro x
  have b : excited F (InfiniteBox.removeMean ψ x) := by
    intro y w
    obtain ⟨c,rfl⟩ := p y w
    rw [inner_smul_left,t.centered,mul_zero]
  have h := ((exp_fades v ‖InfiniteBox.removeMean ψ x‖).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).pow 2
  rw [zero_pow (by decide)] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun n => ?_) (.of_forall fun n => ?_)
  · rw [fluctuation_eq,t.variance_eq]
    exact sq_nonneg _
  rw [fluctuation_eq,t.variance_eq,centered_advance t]
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (q _ b n).trans_eq ?_
  simp only [Function.comp_apply,NNReal.coe_natCast]
  ring_nf

theorem fades_iff (t : InfiniteBox.Theory l F ψ) (s : ThermalBound.Scalar l r) :
    Fades l ↔ InfiniteBox.UniqueVacuum F ψ := by
  obtain ⟨_,_,_,_,f,p,_,v,a⟩ := s
  exact ⟨fun w => w.unique t,fades_of_gap t v (t.trace_gap f a p v)⟩

lemma Fades.reflects (w : Fades l) (p : Function.Injective P.pos) :
    ReflectsAway l P := by
  let Q := shift P (offset P)
  have u : Upper Q := ⟨(moved p).1,fun k => (moved p).2 k 2⟩
  let x : StateWord := ⟨_,Q,u⟩
  intro δ h
  obtain ⟨n,v⟩ := ((w x).eventually (Metric.ball_mem_nhds _ h)).exists
  rw [Real.dist_eq,sub_zero] at v
  refine ⟨offset P + clock ((n:ℝ≥0):ℝ),?_⟩
  have y : shift P (offset P + clock ((n:ℝ≥0):ℝ)) = (InfiniteBox.advance x n).data := by
    change Plan.mk P.labels _ = Plan.mk P.labels _
    congr 1
    funext i j
    exact (add_assoc _ _ _).symm
  rw [y]
  exact ⟨(InfiniteBox.advance x n).upper,v⟩

#print axioms fades_of_gap
#print axioms fades_iff
#print axioms Fades.reflects

end YMCS.Marked.InfiniteBox.Cylinder
