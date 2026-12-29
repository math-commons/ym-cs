import MarkedFamily

/-!
# One vector represents all sufficiently long marked traces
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

variable {ι : Type} [Fintype ι]
open scoped InnerProductSpace ENNReal
open Stress (unitWeight heatMass unit_bounds heat_mass_sum)
variable {R Q : ℝ} {g : ℝ → ℂ}

lemma traceAt_eq (h : HeatList (fun t => Stress.rect Z₀ t X Y) W) (t : ℝ) :
    traceAt Z₀ X Y (log (W 0)) t =
      heatMass (fun t => Stress.rect Z₀ t X Y) W t := by
  rw [Stress.mass_log h,traceAt,mul_comm (log _)]

lemma positive_time (p : 0 < R) (q : R < T) : 0 < T-R/2 := by linarith

def Expansion (h : HeatList f W) (p : 0 < R) (g : ℝ → ℂ) (K : ℝ) :=
  ∃ y : SeriesSpace, ‖y‖^2 ≤ |K| ∧
    ∀ (T : ℝ) (q : R < T), ⟪y,heatVector h (positive_time p q)⟫_ℂ =
      (heatMass f W T : ℂ) * g T

lemma expansion_of_gram (h : HeatList f W) (p : 0 < R)
    (w : ∀ {I : Type} [Fintype I] (u : I → ℝ), (∀ i, 0 < u i) → ∀ x : I → ℂ,
      ‖∑ i, x i * heatMass f W (R+u i) * g (R+u i)‖^2 ≤
      K * (∑ i, ∑ k, conj (x i)*x k * heatMass f W (R+u i+u k)).re) :
    Expansion h p g K := by
  let A : Set.Ioi R → SeriesSpace := fun t => heatVector h (positive_time p t.prop)
  let B : Set.Ioi R → ℂ := fun t => (heatMass f W t : ℂ)*g t
  have v : GramBound A B K := by
    intro I a b x
    have y := w (fun i => (b i).val-R) (fun i => sub_pos.mpr (b i).prop) x
    have i (j k : I) : ⟪A (b j),A (b k)⟫_ℂ =
        (heatMass f W ((b j).val+((b k).val-R)) : ℂ) := by
      unfold A
      rw [heatVector_inner]
      congr 2
      ring
    simp only [i,B,← mul_assoc]
    simpa only [add_sub_cancel] using y
  obtain ⟨y,b,a⟩ := v.vector
  exact ⟨y,b,fun T t => a ⟨T,t⟩⟩

#print axioms traceAt_eq
#print axioms positive_time
#print axioms expansion_of_gram

end YMCS.Marked.InfiniteBox.Cylinder
