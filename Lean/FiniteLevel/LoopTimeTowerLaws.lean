import LoopTimeUltra
/-!
# A shared limit of all Wilson words and all separated clover readings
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

abbrev Family := Choices (I:=Index) Prod.fst Prod.snd
def experiment (C : Family) := series Prod.fst Prod.snd C

structure Law (l : ℕ) (μ : ℝ) (u : Ultrafilter Index) (C : Family)
    (Q : ProbabilityMeasure TraceBox) (S : Grid.Data) : Prop where
  clovers : Clovers l u
  spatial : EqualTime (experiment C) l u Q
  timed : (experiment C).HasLimit u l S
  reconstructed : ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H), Nonempty (Model S H)
  gap : Grid.HasGap μ S

theorem law (s : ThermalBound.Scalar l r) {u : Ultrafilter Index} (e : (u : Filter Index) ≤ tower)
    (a : Prepared u l μ Prod.fst Prod.snd) (p : 0 < μ) (C : Family) :
    ∃ Q S, Law l μ u C Q S := by
  obtain ⟨S,h⟩ := limit_exists (a.grows C) l
  obtain ⟨Q,q⟩ := equal_time (a.grows C) l
  exact ⟨Q,S,clovers s e,q,h,h.euclidean.reconstruct,bath_gap a h p⟩

theorem common (s : ThermalBound.Scalar l r) :
    InfiniteBox.Constructed l ∧
    ∃ μ, 0 < μ ∧ InfiniteBox.Decay l μ ∧
      ∀ u : Ultrafilter Index, (u : Filter Index) ≤ tower →
        ∀ C : Family, ∃ Q S, Law l μ u C Q S := by
  obtain ⟨μ,p,v,d⟩ := tower_scalar s
  exact ⟨InfiniteBox.construct s,μ,p,v,fun _ e => law s e (d e) p⟩

theorem universal (s : ThermalBound.Scalar l r) :
    ∃ (μ : ℝ) (u : Ultrafilter Index), 0 < μ ∧ (u : Filter Index) ≤ tower ∧
      ∀ C : Family, ∃ Q S, Law l μ u C Q S := by
  obtain ⟨_,μ,p,_,h⟩ := common s
  exact ⟨μ,Ultrafilter.of tower,p,Ultrafilter.of_le tower,h _ (Ultrafilter.of_le tower)⟩

end Bath

#print axioms Bath.law
#print axioms Bath.common
#print axioms Bath.universal

end YMCS.Torus.WilsonLoop.Time
