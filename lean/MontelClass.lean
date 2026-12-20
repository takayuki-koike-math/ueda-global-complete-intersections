import PhaseLimit
import MixedConnected
import OrthogonalLimit

open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext Cech.realModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000
namespace KT3.Laurent
noncomputable section
variable {Y : TopCat.{0}} {E J B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {d : ℕ} {S : Set (ChartPair E J)} {I : Set J} {R ρ₀ : ℝ}

/-- The Cech and coordinate data represent the same normalized sequence.
The estimates on Laurent polynomials come from the countersequence. -/
structure LocalModel (Y : TopCat.{0}) (B : Type) (d : ℕ)
    (X : Countersequence S I ρ₀) (R : ℝ) where
  outer : B → Set Y
  inner : B → Opens Y
  opens : ∀ j, IsOpen (outer j)
  ne : ∀ j, (outer j).Nonempty
  sub : ∀ j, ↑(inner j) ⊆ outer j
  total : iSup inner = ⊤
  U : B → Set (Fin d → ℂ)
  K : B → Set (Fin d → ℂ)
  ho : ∀ j, IsOpen (U j)
  conn : ∀ j, IsPreconnected (U j)
  compact : ∀ j, IsCompact (K j)
  inside : ∀ j, K j ⊆ U j
  z : B → Y → (Fin d → ℂ)
  coord : ∀ j p, p ∈ outer j → z j p ∈ U j
  innerCoord : ∀ j p, p ∈ inner j → z j p ∈ K j
  idx : B → (Fin d → ℂ) → J
  baseCover : ∀ i ∈ I, ∃ j, ∃ x ∈ K j, idx j x = i
  holo : ∀ j n, DifferentiableOn ℂ (fun x => (X n).c (idx j x)) (U j)
  edge : ℕ → Edges inner Torus
  closed : ∀ n, Cech.Closed (edge n)
  mixed : ∀ j k p, p ∈ outer j → p ∈ inner k →
    ∃ D ∈ S, idx j (z j p) = D.left D.p ∧ idx k (z k p) = D.right D.p ∧
      (∀ r, 0 < r → r ≤ ρ₀ → Nonempty (MixedDisc S D R r)) ∧
      (p ∈ inner j → ∀ n, transition (edge n) j k p = D.t⁻¹ ^ (X n).m)

variable {X : Countersequence S I ρ₀}
namespace LocalModel
variable (M : LocalModel Y B d X R)

def sectionAt (n : ℕ) (j : B) (p : Y) := (X n).c (M.idx j (M.z j p))

theorem residual (hR : 0 < R) (hr : 0 < ρ₀) (n : ℕ) :
    Residual M.inner (transition (M.edge n)) (M.sectionAt n) (shrinking 1 n) := by
  intro j k p hj hk
  obtain ⟨D,hD,ej,ek,discs,he⟩ := M.mixed j k p (M.sub j hj) hk
  obtain ⟨hp,hle⟩ := shrinking_mem hr n
  obtain ⟨disc⟩ := discs _ hp hle
  rw [sectionAt,sectionAt,ej,ek,he hj n,norm_sub_rev]
  exact (disc.gamma_bound hD hR hp (X n).compatible (X n).circle).trans (X n).small.le

theorem connected [PreconnectedSpace Y] : ConnectedSlices S R ρ₀ M.U M.idx := by
  refine connectedSlices_of_mixed_cover M.outer (fun i => M.inner i) M.opens M.ne M.sub ?_ ?_
  · intro p
    exact Opens.mem_iSup.mp (show p ∈ iSup M.inner by rw [M.total]; trivial)
  · intro j k p hj hk
    obtain ⟨D,hD,ej,ek,discs,_⟩ := M.mixed j k p hj hk
    exact ⟨M.z j p, M.coord _ _ hj, M.z k p, M.coord _ _ (M.sub _ hk),D,hD,ej,ek,discs⟩

def Normalized (φ : ℕ → ℕ) (b : B → ℂ) : Prop :=
  StrictMono φ ∧ ∀ j, ‖b j‖ = 1 ∧
    TendstoLocallyUniformlyOn (fun n x => (b j)⁻¹ * (X (φ n)).c (M.idx j x))
      (fun _ => 1) atTop (M.U j)

variable [Fintype B]

theorem normalize [PreconnectedSpace Y] (hR : 0 < R) (hr : 0 < ρ₀) :
    ∃ φ b, M.Normalized φ b :=
  rotate_limit X hR hr M.ho M.conn M.compact M.inside M.idx M.baseCover M.connected
    (u := fun j n x => (X n).c (M.idx j x)) M.holo (fun _ _ _ _ => rfl)

variable {φ : ℕ → ℕ} {b : B → ℂ}

theorem vanishes (hR : 0 < R) (hr : 0 < ρ₀) (h : M.Normalized φ b) :
    KT3.Phases.Vanishes (M.edge ∘ φ) b := by
  apply KT3.Phases.of_sections _ _ (M.sectionAt ∘ φ)
  · intro ε hε
    apply eventually_all.mpr
    intro i
    have hh := (tendstoLocallyUniformlyOn_iff_forall_isCompact (M.ho i)).mp
      (h.2 i).2 (M.K i) (M.inside i) (M.compact i)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hh ε hε] with n hn
    intro p hp
    have hx := hn _ (M.innerCoord i p hp)
    have hi := (h.2 i).1
    have hne : b i ≠ 0 := norm_ne_zero_iff.mp (hi.trans_ne one_ne_zero)
    rw [dist_comm, dist_eq_norm] at hx
    change ‖(X (φ n)).c (M.idx i (M.z i p))-b i‖ ≤ ε
    have he (z : ℂ) : ‖(b i)⁻¹ * z - 1‖ = ‖z-b i‖ := by
      rw [← inv_mul_cancel₀ hne,← mul_sub,norm_mul,norm_inv,hi,inv_one,one_mul]
    exact (he _).symm.le.trans hx.le
  · intro ε hε
    filter_upwards [((shrinking_zero 1).comp h.1.tendsto_atTop).eventually
      (gt_mem_nhds hε)] with n hn
    intro i j x hi hj
    exact (M.residual hR hr (φ n) i j x hi hj).trans hn.le

def cls (n : ℕ) := Cech.classOf M.total (M.edge n) (M.closed n)

variable [CompactSpace Y] [T2Space Y] [PreconnectedSpace Y]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem montel_class_limit (A : ComplexGeometry.Atlas Y)
    (e : Cech.Class Y ℝ ≃ₗ[ℝ] F) {D : ℝ} (hD : Larger e.toLinearMap D)
    (hR : 0 < R) (hr : 0 < ρ₀) :
    letI := unitaryMetric A e hD
    ∃ φ b, M.Normalized φ b ∧ Tendsto (M.cls ∘ φ) atTop (𝓝 0) := by
  let := unitaryMetric A e hD
  obtain ⟨φ,b,h⟩ := M.normalize hR hr
  exact ⟨φ,b,h,(M.vanishes hR hr h).class_limit A (fun j => (h.2 j).1)
    M.total (fun n => M.closed (φ n)) e hD⟩

end LocalModel
end
end KT3.Laurent

#print axioms KT3.Laurent.LocalModel.residual
#print axioms KT3.Laurent.LocalModel.connected
#print axioms KT3.Laurent.LocalModel.normalize
#print axioms KT3.Laurent.LocalModel.vanishes
#print axioms KT3.Laurent.LocalModel.montel_class_limit
