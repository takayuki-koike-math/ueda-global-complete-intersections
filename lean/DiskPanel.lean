import DiskAngular
import DiskBoundary
import LevelPolar

/-! # Angular coordinates on both level atlases of a normal disk tube -/
namespace ANNS.NormalTube.AngularFrame
open Bundle NormalGeometry Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold
open ANNS.BoxFormStokes ANNS.EmbeddedBoundary ANNS.ChapterIII.ComplexTangent
open KT3.SerreTube.Face
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
set_option maxRecDepth 7000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 65536

variable {F E : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y M : Type} [TopologicalSpace Y] [ChartedSpace F Y]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {g : NativeMetric E M} {i : Y → M} [FiniteDimensional ℝ E] [T2Space M]
    (V : AngularFrame g F i) (T : DiskTube g F i) {t : ℝ}
    (ht : 0 < t) (hr : t < T.bound)
    {d n : ℕ} {A : PositiveAtlas E M n} (s : Side)
    {x : M} (P : LevelChart A (fun y => s.definer t (T.radius y)) x)

/-- The frame is used only at points lying on this single patch.
Any choice on the other fibres is allowed. -/
def RegularHere (U : Set M) (t : ℝ) : Prop :=
  ∀ p, V.circle t p ∈ U → ContinuousAt V.e (p.1,t • KT3.Normal.dir p.2)

include ht hr in
theorem window (h : V.RegularHere P.patch.ambient t) :
    Window P.patch (V.circle t) period where
  cont p hp := V.continuousAt T ht.le hr.le (h p hp)
  on_face p hp := by
    have hz : s.definer t (T.radius (V.circle t p)) = 0 := by
      rw [V.radius T ht.le hr.le,Side.definer_eq,sub_self,mul_zero]
    exact ⟨hz.ge,(P.levels _ hp).mp hz⟩
  one := V.injective T ht hr.le
  onto z hz := by
    have h : s.definer t (T.radius (param P.patch z)) = 0 := by
      apply (P.levels _ (P.a.e.map_target hz)).mpr
      rw [P.a.e.right_inv hz]
      rfl
    apply V.onto T hr
    rw [Side.definer_eq] at h
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp h).resolve_left (by cases s <;> simp [Side.out])

variable (c : OpenPartialHomeomorph Y (H d)) (Φ : Space n ≃L[ℝ] H d × ℝ)

def polar (w : Model n) : M := V.circle (w 0) (chart c Φ (tail n w))

omit [T2Space M] in
theorem slice (z : Space n) :
    V.polar c Φ (KT3.SerreTube.Face.insert t z) = V.circle t (chart c Φ z) := by
  rw [polar,insert_zero]
  rfl

include ht hr in
theorem radial (z : Space n) :
    ∀ᶠ w in 𝓝 (KT3.SerreTube.Face.insert t z), T.radius (V.polar c Φ w) = w 0 := by
  have h : (fun p : Model n => p 0) ⁻¹' Ioo 0 T.bound ∈
      𝓝 (KT3.SerreTube.Face.insert t z) :=
    (continuous_apply 0).continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds ⟨ht,hr⟩)
  filter_upwards [h] with w hw
  exact V.radius T hw.1.le hw.2.le _

theorem sphere_cont {Z : Type} [TopologicalSpace Z]
    {r : Z → ℝ} {f : Z → Y × ℝ} {z : Z}
    (hr : ContinuousAt r z) (hf : ContinuousAt f z)
    (ha : 0 ≤ r z) (hb : r z ≤ T.bound)
    (h : ContinuousAt V.e ((f z).1,r z • KT3.Normal.dir (f z).2)) :
    ContinuousAt (fun x => V.circle (r x) (f x)) z := by
  let a := fun w => ((f w).1,r w • KT3.Normal.dir (f w).2)
  have hc : ContinuousAt a z := hf.fst.prodMk_nhds
    (hr.smul (KT3.Normal.continuous_dir.continuousAt.comp (f := fun w => (f w).2) hf.snd))
  have he : ContinuousAt (V.e ∘ a) z := h.comp (f := a) hc
  have hg : (V.e ∘ a) z ∈ (T.N.toChart T.z).source := V.in_tube T ha hb (f z)
  exact ((T.N.toChart T.z).continuousAt hg).comp he

include ht hr in
theorem polar_cont (h : V.RegularHere P.patch.ambient t)
    (z : Space n) (hz : z ∈ windowSet P.patch (V.circle t) period c Φ) :
    ContinuousAt (V.polar c Φ) (KT3.SerreTube.Face.insert t z) := by
  let f := chart c Φ ∘ tail n
  let q := KT3.SerreTube.Face.insert t z
  have h₀ : ContinuousAt f q :=
    (chart_cont (Φ := Φ) (c := c) (z := z) hz.1.1).comp
      (f := (tail n : Model n → Space n)) (tail n).continuous.continuousAt
  refine V.sphere_cont T (r := fun p : Model n => p 0)
    (continuous_apply 0).continuousAt h₀ ?_ ?_ ?_
  · exact ht.le
  · exact hr.le
  · exact h (chart c Φ z) hz.2

/-- Geometric inputs are restricted to the footprint of the level patch.
Continuity of the frame away from this set is irrelevant. -/
structure LocalRead where
  regular : V.RegularHere P.patch.ambient t
  cover : KT3.SerreTube.Face.base P.patch (V.circle t) period ⊆ c.source ×ˢ univ
  reference : ∀ z ∈ windowSet P.patch (V.circle t) period c Φ, ∃ q : M,
    V.circle t (chart c Φ z) ∈ (A.ref q).e.source ∧
    ContDiffAt ℝ 1 ((A.ref q).e ∘ V.polar c Φ) (KT3.SerreTube.Face.insert t z) ∧
    0 < (fderiv ℝ ((A.ref q).e ∘ V.polar c Φ) (KT3.SerreTube.Face.insert t z)).det

def coordinates (ht : 0 < t) (hr : t < T.bound)
    (D : V.LocalRead T s P c Φ) :
    PolarCoordinates P.patch (V.circle t) period c Φ s t := by
  let L : LevelPolar (Γ := V.circle t) P c Φ s t :=
    { cover := D.cover
      Ψ := V.polar c Φ
      slice := V.slice c Φ
      cont := V.polar_cont T ht hr s P c Φ D.regular
      radius := fun z _ => (V.radial T ht hr c Φ z).mono
        (fun _ h => congrArg (s.definer t) h)
      reference := by
        intro z hz
        obtain ⟨q,hq,hs,hp⟩ := D.reference z hz
        exact ⟨q,by rwa [slice],hs,hp⟩ }
  exact L.ofWindow (V.window T ht hr s P D.regular)

end
end ANNS.NormalTube.AngularFrame

#print axioms ANNS.NormalTube.AngularFrame.window
#print axioms ANNS.NormalTube.AngularFrame.radial
#print axioms ANNS.NormalTube.AngularFrame.polar_cont
#print axioms ANNS.NormalTube.AngularFrame.coordinates
