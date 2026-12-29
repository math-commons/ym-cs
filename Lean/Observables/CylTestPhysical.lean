import CylTestFloor

/-!
# Cylinder gap and activity from cutoff data alone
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
variable {S : Base} {R θ τ α : ℝ}
open Stress (effective heatMass)

def ActiveTheory (S : Base) (l : ℕ) (μ : ℝ) :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V),
    CompleteSpace V ∧ ∃ (B : CommonTime.Flow V) (ψ : Word S → V),
      Theory l B ψ ∧ CommonTime.Active B ∧ Gap B μ

theorem Pass.proves {x : Word S} (h : Pass l d θ x n) (p : 0 < d) (m : Floor S l d) :
    0 < testRate θ (2*n) ∧ Survives S l ∧ Gapped S l (testRate θ (2*n)) ∧
    ActiveTheory S l (testRate θ (2*n)) := by
  obtain ⟨Z₀,k,f⟩ := Stress.actual (l:ℤ)
  obtain ⟨W,i⟩ := k.trace.lists S.px S.py
  obtain ⟨r,a⟩ := (pass_iff f).mp h
  obtain ⟨_,w,q,b⟩ := success f i ((block_iff (S:=S) f i).mp m) p r a
  obtain ⟨V,n₁,j,c,B,ψ,t⟩ := construct S l
  exact ⟨q,w,b,V,n₁,j,c,B,ψ,t,t.active.mpr w,b t⟩

theorem Pass.simple {x : Word S} (h : Pass l 1 θ x n) :
    0 < testRate θ (2*n) ∧ Survives S l ∧ Gapped S l (testRate θ (2*n)) ∧
    ClusterBound S l (testRate θ (2*n)) ∧
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V),
      CompleteSpace V ∧ ∃ (B : CommonTime.Flow V) (ψ : Word S → V),
        Theory l B ψ ∧ UniqueVacuum B ψ ∧ CommonTime.Active B ∧ Gap B (testRate θ (2*n)) := by
  obtain ⟨Z₀,k,f⟩ := Stress.actual (l:ℤ)
  obtain ⟨W,i⟩ := k.trace.lists S.px S.py
  obtain ⟨r,a⟩ := (pass_iff f).mp h
  obtain ⟨e,w,q,b⟩ := success f i (Flat.one W) one_pos r a
  obtain ⟨V,n₁,j,c,B,ψ,t⟩ := construct S l
  have g := t.unique f i e
  exact ⟨q,w,b,t.cluster_of_gap (b t) g,V,n₁,j,c,B,ψ,t,g,t.active.mpr w,b t⟩

#print axioms Pass.proves
#print axioms Pass.simple

end YMCS.Marked.InfiniteBox.Cylinder
