import PairContrast

/-!
# Necessary and sufficient eight-copy test for a nonzero excitation
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
open MeasureTheory
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length priceAt)
open ThermalBound (Scalar)
open Five Five.Exterior
open scoped InnerProductSpace ComplexConjugate ComplexOrder
variable {N : Shape} {r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}

variable {F G : Field N → ℂ} {β : ℝ} {k : ℤ}
variable {ι : Type} {U : Filter ι} {A : ι → Plan m} {D : ι → ℝ}

variable {u v : ℝ}

open Free
variable {a b c d : ℕ}
open BoxControl (small quoted)
open LimitRank (Fast pref)
variable {z μ : ℝ} {E : ℕ → ℝ}


variable {q o : ℕ}

open Elementary (atom upright mixed diagonal signal mixed_sign diagonal_sign)
variable {p₀ : Label} {τ : ℝ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {φ : StateWord → V} {L : CommonTime.Flow V}

lemma Schedule.intervals (a : Schedule l E) (s : Scalar l r) (g : Theory l L φ)
    (e : parity 2 p₀ = 1) (v : 0 < τ) :
    Tendsto (fun n => lower l n (E n) p₀ τ) atTop (𝓝 (plane l (upright p₀ τ)).re) ∧
    Tendsto (fun n => higher l n (E n) p₀ τ) atTop (𝓝 (plane l (upright p₀ τ)).re) := by
  have q := a.loss s (site_valid p₀ v)
  have b := pair_grows s (site_valid p₀ v)
  rw [site_mean g p₀ e v] at b
  exact ⟨by simpa only [sub_zero,lower] using b.sub q,by simpa only [add_zero,higher] using b.add q⟩

theorem Schedule.passes (a : Schedule l E) (s : Scalar l r) (h : Survives l) :
    ∀ᶠ n in atTop, Pass l n (E n) := by
  obtain ⟨_,_,_,_,_,_,_,_,g⟩ := construct s
  obtain ⟨j,p⟩ := (Elementary.choice_iff s).mp h
  have v : ∀ᶠ n : ℕ in atTop, 2 < (n:ℝ)/3 :=
    (tendsto_natCast_atTop_atTop.atTop_div_const
      (by norm_num : (0:ℝ) < 3)).eventually (eventually_gt_atTop 2)
  cases j
  · rw [Elementary.signal_even,sub_pos] at p
    exact v.and (((a.intervals s g diagonal_sign two_pos).2.eventually_lt
      (a.intervals s g diagonal_sign one_pos).1 p).mono fun _ y => Or.inr y)
  rw [Elementary.signal_odd] at p
  exact v.and (((a.intervals s g mixed_sign one_pos).1.eventually
    (lt_mem_nhds p)).mono fun _ y => Or.inl y)

theorem exact_test (s : Scalar l r) : ∃ E, Schedule l E ∧
    (Survives l ↔ ∃ n, Bounds l n (E n) ∧ Pass l n (E n)) ∧
    (Survives l ↔ ∀ᶠ n in atTop, Pass l n (E n)) := by
  obtain ⟨E,v,b⟩ := uniform s
  have a : Schedule l E := ⟨v,b⟩
  refine ⟨E,a,⟨fun h => (b.and (a.passes s h)).exists,?_⟩,a.passes s,?_⟩
  · rintro ⟨_,q,p⟩
    exact p.active s q
  intro y
  obtain ⟨_,q,p⟩ := (b.and y).exists
  exact p.active s q

#print axioms Schedule.intervals
#print axioms Schedule.passes
#print axioms exact_test

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
