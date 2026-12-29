import LoopTimeBathChoice
/-!
# Wilson activity on a thermal diagonal is detected by three finite moments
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

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Bath
open InfiniteBox Rigid
open LengthChange (Port rect square)
open BoxControl (full unit cut fine)
open Five.Exterior.LimitRank (Fast pref)
variable {c d r s n t l m : ℕ} {w : Mesh 1} {μ z : ℝ} {P : Period → ℝ}

open CommonTime Transfer
variable {L : ℕ → ℕ} {W : ℕ → Mesh 1} {C : Choices L W}

theorem activity (d : Prepared atTop l μ L W) (p : 0 < μ)
    (C : Choices L W) :
    (series L W C).GappedLimit l μ ↔
      (series L W C).Seen atTop l (step ∘ W) := by
  let G := series L W C
  have h := d.clock C
  constructor
  · rintro ⟨φ,_,S,H,i,j,f,A,k,g,x,_⟩
    obtain ⟨v,c,u,b⟩ := (A.seen_active g (h.along k.1.tendsto_atTop)).mp x
    exact ⟨v,c,u,k.1.tendsto_atTop.frequently b⟩
  rintro ⟨v,c,u,b⟩
  obtain ⟨φ,_,S,Q,k,_,g,e⟩ := Grid.choose_rows (d.grows C) l
    (P:=fun _ j => c ≤ G.bent l (step ∘ W) v 2 j) (fun _ => b)
  obtain ⟨H,i,j,f,⟨A⟩⟩ := g.euclidean.reconstruct
  refine ⟨φ,Q,S,H,i,j,f,A,k,g,?_,every d p C φ k.1 S g H A⟩
  exact (A.seen_active g (h.along k.1.tendsto_atTop)).mpr
    ⟨v,c,u,(Eventually.of_forall e).frequently⟩

theorem persistent_activity (d : Prepared atTop l μ L W) (C : Choices L W) :
    (series L W C).Every l Signal ↔ (series L W C).Live l (step ∘ W) :=
  Grid.every_signal (d.grows C) (d.clock C)

theorem scalar_with_clovers (s : ThermalBound.Scalar l r) :
    InfiniteBox.Constructed l ∧
    ∃ μ : ℝ, 0 < μ ∧ InfiniteBox.Decay l μ ∧
      ∃ W : ℕ → Mesh 1, Prepared atTop l μ id W ∧
        ∀ C : Choices id W, (series id W C).Every l (Grid.HasGap μ) ∧
          ((series id W C).GappedLimit l μ ↔ (series id W C).Seen atTop l (step ∘ W)) := by
  refine ⟨InfiniteBox.construct s,?_⟩
  obtain ⟨_,_,_,μ,g,x,_,y,h⟩ := s
  obtain ⟨W,a,_⟩ := prepare g h x y (Pred:=fun _ _ => True)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => trivial)
  exact ⟨μ,y,InfiniteBox.trace_decay g h x y,W,a,fun C => ⟨every a y C,activity a y C⟩⟩

end Bath

#print axioms Bath.activity
#print axioms Bath.persistent_activity
#print axioms Bath.scalar_with_clovers

end YMCS.Torus.WilsonLoop.Time
