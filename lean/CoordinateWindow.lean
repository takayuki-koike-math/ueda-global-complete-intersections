import CoordinateChoice

/-! # Product windows with prescribed trace for a topological embedding -/
open TopologicalSpace Filter Set Metric
open scoped Classical Topology
noncomputable section
namespace KT3.CoordinateChoice
variable {X Y E F : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [MetricSpace E] [MetricSpace F]

structure Window (f : Y → X) (p : Y) (w : F) (e : OpenPartialHomeomorph X (E × F))
    (d : OpenPartialHomeomorph Y E) (S : Set X) where
  larger : Opens X
  sub : (larger : Set X) ⊆ S
  src : (larger : Set X) ⊆ e.source
  center : p ∈ d.source
  trace : ∀ y, f y ∈ larger → y ∈ d.source ∧ e (f y) = (d y,w)
  r : ℝ
  pos : 0 < r
  base : closedBall (d p) r ⊆ d.target ∩ d.symm ⁻¹' (f ⁻¹' (larger : Set X))
  ambient : closedBall (d p,w) r ⊆ e.target ∩ e.symm ⁻¹' (larger : Set X)

variable {f : Y → X} {p : Y} {w : F} {e : OpenPartialHomeomorph X (E × F)}
    {d : OpenPartialHomeomorph Y E} {S : Set X}

theorem window (hf : Topology.IsInducing f) (hp : p ∈ d.source)
    (hx : f p ∈ e.source) (hs : S ∈ 𝓝 (f p))
    (ha : ∀ᶠ y in 𝓝 p, e (f y) = (d y,w)) :
    Nonempty (Window f p w e d S) := by
  have hh := on_branch hf ((d.open_source.eventually_mem hp).and ha)
  obtain ⟨D,hD,ho,hm⟩ := mem_nhds_iff.mp
    (inter_mem hs (inter_mem (e.open_source.mem_nhds hx) (show {x | ∀ y, f y = x →
      y ∈ d.source ∧ e (f y) = (d y,w)} ∈ 𝓝 (f p) from hh)))
  let L : Opens X := ⟨D,ho⟩
  obtain ⟨a,pa,ba⟩ := radius e hx (ho.mem_nhds hm)
  obtain ⟨b,pb,bb⟩ := radius d hp ((hf.continuous.continuousAt).preimage_mem_nhds
    (ho.mem_nhds hm))
  rw [ha.self_of_nhds] at ba
  exact ⟨⟨L,hD.trans inter_subset_left,fun _ h => (hD h).2.1,hp,
    fun y h => (hD h).2.2 y rfl,min a b,lt_min pa pb,
    (closedBall_subset_closedBall (min_le_right _ _)).trans bb,
    (closedBall_subset_closedBall (min_le_left _ _)).trans ba⟩⟩

theorem finite_selection [CompactSpace Y] (U : Y → Opens Y) (h : ∀ y, y ∈ U y)
    (a : Y → ℝ) (ha : ∀ y, 0 < a y) :
    ∃ (m : ℕ) (g : Fin m → Y) (R : ℝ), 0 < R ∧
      (∀ j, R < a (g j)) ∧ (∀ y, ∃ j, y ∈ U (g j)) ∧ Function.Injective g := by
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun p => (U p : Set Y))
    (fun p => (U p).isOpen) (fun p _ => mem_iUnion.mpr ⟨p,h p⟩)
  let v := Fintype.equivFin ↥s
  let g := fun j => (v.symm j).val
  have small : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, t < a (g j) :=
    eventually_all.mpr (fun j => (gt_mem_nhds (ha (g j))).filter_mono nhdsWithin_le_nhds)
  obtain ⟨R,hR,hb⟩ := (Eventually.and (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin) small).exists
  refine ⟨_,g,R,hR,hb,?_,Subtype.val_injective.comp v.symm.injective⟩
  intro p
  obtain ⟨q,hq⟩ := mem_iUnion.mp (hs (mem_univ p))
  obtain ⟨hm,hp⟩ := mem_iUnion.mp hq
  exact ⟨v ⟨q,hm⟩,by unfold g; rw [v.symm_apply_apply]; exact hp⟩

end KT3.CoordinateChoice
end
#print axioms KT3.CoordinateChoice.window
#print axioms KT3.CoordinateChoice.finite_selection
