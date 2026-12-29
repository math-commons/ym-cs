import LongPaths

/-!
# A criterion for commuting the time limit with spatial exhaustion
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

def ComparableBases (J : Filter ι) (B₀ : ι → Base) :=
  ∃ (L : ι → ℝ) (M : ℝ), 0 < M ∧ Tendsto L J atTop ∧
    ∀ᶠ i in J, (B₀ i).x ∈ Set.Icc (L i) (M*L i) ∧ (B₀ i).y ∈ Set.Icc (L i) (M*L i)

lemma ComparableBases.grows (h : ComparableBases J B₀) : ∃ N, Grows J B₀ N := by
  obtain ⟨L,M,v,g,y⟩ := h
  refine ⟨fun i => ⌊L i/2⌋₊,tendsto_nat_floor_atTop.comp (g.atTop_div_const two_pos),2*M,?_⟩
  filter_upwards [y,g.eventually (eventually_ge_atTop 4)] with i j p
  have n : 2*(⌊L i/2⌋₊:ℝ) ≤ L i := by
    linarith only [Nat.floor_le (show 0 ≤ L i/2 by linarith)]
  have r : L i ≤ 2*(2*(⌊L i/2⌋₊:ℝ)) := by
    linarith only [p,Nat.lt_floor_add_one (L i/2)]
  have b := mul_le_mul_of_nonneg_left r v.le
  rw [← mul_assoc,mul_comm M 2] at b
  exact ⟨⟨n.trans j.1.1,j.1.2.trans b⟩,⟨n.trans j.2.1,j.2.2.trans b⟩⟩

def Iterates (l : ℕ) :=
  ∀ {ι : Type} {J : Filter ι} {B₀ : ι → Base}, ComparableBases J B₀ →
    ∀ {m : ℕ} (P : Plan m), Function.Injective P.pos →
    (∀ᶠ i in J, Tendsto (torus l (B₀ i).x (B₀ i).y P) atTop
      (𝓝 (limit l (B₀ i).x (B₀ i).y P))) ∧
    Tendsto (fun i => limit l (B₀ i).x (B₀ i).y P) J (𝓝 (plane l P))

theorem Unrestricted.order (h : Unrestricted l κ) (q : 0 < κ) : Iterates l := by
  intro ι J B₀ t m P p
  obtain ⟨N,w⟩ := t.grows
  exact h.iterated q w p

theorem order_at_one (s : ThermalBound.Scalar l 1) :
    Iterates l ∧ InfiniteBox.Constructed l ∧ ∃ σ, 0 < σ ∧ UniformCylinders l σ := by
  obtain ⟨g,κ,q,w⟩ := rank_one s
  exact ⟨w.order q,InfiniteBox.construct s,g⟩

#print axioms ComparableBases.grows
#print axioms Unrestricted.order
#print axioms order_at_one

end YMCS.Marked.InfiniteBox.Cylinder
