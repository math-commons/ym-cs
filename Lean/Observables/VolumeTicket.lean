import VolumeCap

/-!
# Extending a scalar profile and controlling the cost of one clover comparison
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
open BoxControl (priceAt price_limit small cheap)
variable {Z₀ : Period → ℝ} {z : ℝ}
variable {A B D : Beam} {u v M : ℝ}
open Five.Exterior.LimitRank (pref Fast)


variable {E : ℝ} {α : Type} {φ : Filter α} {D₃ : α → Period}
open Variation (factor deviation)

open Corner.Clover (recordAt Growing Batch)
variable {G₁ : α → Mesh 1} {Z₁ : α → Fin m → Axis → ℤ}

open Torus.ObservationGrid (cell)
variable {V₁ W₁ : ℝ}

theorem profile_trace (f : Replicas.Profile l Z₀) : Five.Trace (Stress.rect Z₀) := by
  obtain ⟨Q,g,h⟩ := Stress.actual l
  have e {t x y : ℝ} (a : 0 < t) (b : 0 < x) (c : 0 < y) :
      Stress.rect Z₀ t x y = Stress.rect Q t x y := by
    have p : cell t x y ∈ sizes := by
      intro i
      fin_cases i
      · exact b
      · exact c
      exact a
    haveI := ((Torus.Continuum.thermal_limit one_pos (l:ℤ) one_pos).1.2 _ p).1
    exact tendsto_nhds_unique (f.2 _ p) (h.2 _ p)
  constructor
  · intro t x y a b c
    rw [e a b c,e c a b,g.trace.turn a b c]
  intro x y b c
  obtain ⟨X,a,i,q⟩ := g.trace.lists b c
  refine ⟨X,a,i,fun t p => ?_⟩
  dsimp only
  rw [e p b c]
  exact q t p

def Ticket (Z₀ : Period → ℝ) (z : ℝ) (d n : ℕ) (μ : ℝ) :=
  ∀ t x y V : ℝ, length n ≤ t → length n ≤ x → length n ≤ y →
    factor (length n) t x y ≤ V → deviation d μ (length n) V ≤ 1 →
    LimitRank.CloseAt (Stress.rect Z₀) z d (deviation d μ (length n) V) t x y

lemma tickets (f : Replicas.Profile l Z₀) (g : Fast (Stress.rect Z₀) z d (pref d) μ) :
    ∀ᶠ n in atTop, Ticket Z₀ z d n μ := by
  obtain ⟨S⟩ := spectra (profile_trace f)
  exact Cylinder.length_top.eventually (Variation.rate S g)

lemma Ticket.price (k : Ticket Z₀ z d n μ) (j : 0 < d) (p : 0 < n)
    (a : length n ≤ A.size) (b : length n ≤ B.size) (g : 0 < u)
    (q : factor (length n) (length n + u + u) A.size B.size ≤ V₁)
    (v : deviation d μ (length n) V₁ ≤ 1/2) :
    |LengthChange.factor Z₀ A.size B.size (length n) (length n+u+u)| ≤
      16*deviation d μ (length n) V₁ := by
  have r := BoxControl.positive p
  have t := r.trans_le a
  have w := r.trans_le b
  have h (s : ℝ) (i : length n ≤ s) (o : s ≤ length n+u+u) :=
    k _ _ _ V₁ i a b (le_trans (by unfold Variation.factor; gcongr) q)
      (by linarith : deviation d μ (length n) V₁ ≤ 1)
  have m : (1:ℝ) ≤ d := by exact_mod_cast j
  rw [BoxControl.ratio_identity _ _ _ _ _ z,
    show (length n+(length n+u+u))/2=length n+u by ring]
  exact BoxControl.ratio m (by linarith) (h _ le_rfl (by linarith))
    (h _ (by linarith) le_rfl) (h _ (by linarith) (by linarith))

#print axioms profile_trace
#print axioms tickets
#print axioms Ticket.price

end YMCS.Marked.InfiniteBox
