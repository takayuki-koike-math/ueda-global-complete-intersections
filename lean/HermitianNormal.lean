module

public import ComplexNormalEmbedding
public import HermitianNativeMetric
public import NormalPlaneCoord

/-! # The Hermitian structure of the real normal plane -/

@[expose] public section
noncomputable section
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 65536
set_option maxRecDepth 7600

namespace ANNS.ChapterIII.ComplexGeometry
open ComplexTangent NormalTube NormalGeometry

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {n m : ℕ}
    {f : Y → X} (by' : A.Pure m) {bx : AX.Pure n} (gx : Fundamental.Metric bx)

local notation "TX" => 𝓘(ℝ,H n)
local notation "TY" => 𝓘(ℝ,H m)

theorem Atlas.Pure.J_cast (bx : AX.Pure n) (x : X) :
    letI := bx.charted
    ∀ u : TangentSpace TX x, tangentSpaceCastModel TX x (bx.complexStructure x u) =
      Complex.I • tangentSpaceCastModel TX x u := by
  let := bx.charted
  intro u
  exact Complexification.rotation_apply (tangentSpaceCastModel TX x).toLinearEquiv u

theorem Atlas.Pure.mfderiv_J (bx : AX.Pure n) (h : A.Regular AX f) (y : Y) :
    letI := by'.charted
    letI := bx.charted
    ∀ u : TangentSpace TY y, mfderiv TY TX f y (by'.complexStructure y u) =
      bx.complexStructure (f y) (mfderiv TY TX f y u) := by
  let := by'.charted
  let := bx.charted
  intro u
  apply (tangentSpaceCastModel TX (f y)).injective
  rw [bx.J_cast,by'.mfderiv_real bx h,by'.mfderiv_real bx h,by'.J_cast,map_smul]

namespace Fundamental.Metric

theorem native_J_skew (x : X) :
    letI := bx.charted
    letI := bx.real ∞
    ∀ u v, gx.nativeMetric.inner x (bx.complexStructure x u) v =
      -gx.nativeMetric.inner x u (bx.complexStructure x v) := by
  let := bx.charted
  let := bx.real ∞
  intro u v
  rw [gx.nativeMetric_inner,gx.nativeMetric_inner]
  unfold realPair
  rw [bx.J_cast,bx.J_cast,OneOne.g_eq,OneOne.g_eq,OneOne.h_left,OneOne.h_right]
  simp [Complex.conj_I]

theorem native_J_isometry (x : X) :
    letI := bx.charted
    letI := bx.real ∞
    ∀ u v, gx.nativeMetric.inner x (bx.complexStructure x u) (bx.complexStructure x v) =
      gx.nativeMetric.inner x u v := by
  let := bx.charted
  let := bx.real ∞
  intro u v
  rw [gx.native_J_skew,bx.J_square,map_neg,neg_neg]

theorem native_J_orthogonal (x : X) :
    letI := bx.charted
    letI := bx.real ∞
    ∀ u, gx.nativeMetric.inner x u (bx.complexStructure x u) = 0 := by
  let := bx.charted
  let := bx.real ∞
  intro u
  have h := gx.native_J_skew x u u
  rw [gx.nativeMetric.symm] at h
  exact eq_zero_of_neg_eq h.symm

end Fundamental.Metric

namespace Atlas.Embedding

theorem normal_J (h : A.Embedding AX f) (y : Y) :
    letI := by'.charted
    letI := bx.charted
    letI := bx.real ∞
    ∀ u, u ∈ perpendicular gx.nativeMetric (H m) f y →
      bx.complexStructure (f y) u ∈ perpendicular gx.nativeMetric (H m) f y := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  intro u hu
  apply (mem_perpendicular _ _ _).mpr
  intro w
  rw [gx.native_J_skew,← by'.mfderiv_J bx h.immersion.regular,
    (mem_perpendicular _ _ _).mp hu,neg_zero]

theorem normal_pair_J (h : A.Embedding AX f) (y : Y) :
    letI := by'.charted
    letI := bx.charted
    letI := bx.real ∞
    ∀ u, u ∈ perpendicular gx.nativeMetric (H m) f y →
      gx.nativeMetric.inner (f y) u u = 1 →
      LocalPlane.IsPair gx.nativeMetric (H m) f y u (bx.complexStructure (f y) u) := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  intro u hu he
  exact ⟨hu,h.normal_J by' gx y u hu,he,(gx.native_J_isometry _ u u).trans he,
    gx.native_J_orthogonal _ _⟩

end Atlas.Embedding

theorem Atlas.Pure.real_codim_two (m : ℕ) :
    Module.finrank ℝ (H (m+1)) = Module.finrank ℝ (H m) + 2 := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (H (m+1)),← Module.finrank_mul_finrank ℝ ℂ (H m),
    Complex.finrank_real_complex]
  simp [H,Nat.mul_add]


/-- In a two-dimensional normal space the metric and a unit vector
determine the second orthogonal unit vector up to sign. -/
theorem second_axis {P M : Type*} [TopologicalSpace P] [TopologicalSpace M]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [ChartedSpace F P] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [FiniteDimensional ℝ E] {g : NativeMetric E M} {i : P → M} {y : P}
    {u v w : TangentSpace 𝓘(ℝ,E) (i y)}
    (hd : Module.finrank ℝ (perpendicular g F i y) = 2)
    (hv : LocalPlane.IsPair g F i y u v) (hw : LocalPlane.IsPair g F i y u w) :
    v = w ∨ v = -w := by
  obtain ⟨e,he,hp⟩ := LocalPlane.adapted_plane g y u w hd
  let V : ↥(perpendicular g F i y) := ⟨v,hv.2.1⟩
  let a := g.inner (i y) w v
  have hz : e.symm V = a • Complex.I := by
    rw [(hp hw).2]
    change LocalPlane.coord g (i y) u w v = _
    simp [LocalPlane.coord,hv.2.2.2.2,Complex.real_smul,a]
  have ha : |a| = 1 := by
    have hh := he (e.symm V)
    rw [e.apply_symm_apply,hz,norm_smul,Real.norm_eq_abs,Complex.norm_I,mul_one] at hh
    exact hh.symm.trans ((congrArg Real.sqrt hv.2.2.2.1).trans Real.sqrt_one)
  have hw' : (e Complex.I).val = w := by
    rw [(hp hw).1]
    change Complex.I.re • u + Complex.I.im • w = w
    simp
  have hv' : v = a • w := by
    calc
      v = (e (e.symm V)).val := congrArg Subtype.val (e.apply_symm_apply V).symm
      _ = a • w := by rw [hz,map_smul,Submodule.coe_smul,hw']
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp ha with ha|ha
  · exact Or.inl (by simpa [ha] using hv')
  · exact Or.inr (by simpa [ha] using hv')

namespace Atlas.Embedding
variable {bx : AX.Pure (m+1)} (gx : Fundamental.Metric bx)

theorem normal_pair_sign (h : A.Embedding AX f) (y : Y) :
    letI := by'.charted
    letI := bx.charted
    letI := bx.real ∞
    ∀ u v, LocalPlane.IsPair gx.nativeMetric (H m) f y u v →
      v = bx.complexStructure (f y) u ∨ v = -(bx.complexStructure (f y) u) := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  intro u v huv
  exact second_axis
    (finrank_perpendicular gx.nativeMetric (h.real by' bx) (Pure.real_codim_two m) y)
    huv (h.normal_pair_J by' gx y u huv.1 huv.2.2.1)

theorem normal_pair_sign_cast (h : A.Embedding AX f) (y : Y) :
    letI := by'.charted
    letI := bx.charted
    letI := bx.real ∞
    let e := tangentSpaceCastModel 𝓘(ℝ,H (m+1)) (f y)
    ∀ u v, LocalPlane.IsPair gx.nativeMetric (H m) f y u v →
      e v = Complex.I • e u ∨ e v = -(Complex.I • e u) := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  intro e u v huv
  rcases h.normal_pair_sign by' gx y u v huv with he|he
  · exact Or.inl (by rw [he]; exact bx.J_cast _ _)
  · exact Or.inr (by rw [he,map_neg]; exact congrArg Neg.neg (bx.J_cast _ _))

local notation "TM" => TangentBundle 𝓘(ℝ,H (m+1)) X
local notation "JT" => ModelWithCorners.prod 𝓘(ℝ,H (m+1)) 𝓘(ℝ,H (m+1))

/-- A smooth local choice of a unit normal gives an orthonormal frame
whose second axis is exactly J applied to the first. -/
theorem exists_normal_J (h : A.Embedding AX f) (p : Y) :
    letI := by'.charted
    letI := bx.charted
    letI := bx.real ∞
    ∃ u : (y : Y) → TangentSpace 𝓘(ℝ,H (m+1)) (f y),
      ∀ᶠ y in 𝓝 p, ContMDiffAt TY JT ∞ (fun t => (⟨f t,u t⟩ : TM)) y ∧
        ContMDiffAt TY JT ∞ (fun t => (⟨f t,bx.complexStructure (f t) (u t)⟩ : TM)) y ∧
        LocalPlane.IsPair gx.nativeMetric (H m) f y (u y) (bx.complexStructure (f y) (u y)) := by
  let := by'.charted
  let := bx.charted
  let := by'.real ∞
  let := bx.real ∞
  obtain ⟨u,_,hu⟩ := exists_local_pair gx.nativeMetric (h.real by' bx) (Pure.real_codim_two m) p
  refine ⟨u,?_⟩
  filter_upwards [hu] with y hy
  exact ⟨hy.1,(bx.smooth_J _).comp y hy.1,h.normal_pair_J by' gx y (u y) hy.2.2.1 hy.2.2.2.2.1⟩

end Atlas.Embedding

end ANNS.ChapterIII.ComplexGeometry
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Pure.mfderiv_J
#print axioms ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric.native_J_skew
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Embedding.normal_J
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Embedding.normal_pair_J
#print axioms ANNS.ChapterIII.ComplexGeometry.second_axis
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Embedding.normal_pair_sign
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Embedding.normal_pair_sign_cast
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Embedding.exists_normal_J