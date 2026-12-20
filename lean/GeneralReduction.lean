import ActualPole
import DirectLimit
import PowerReduction

/-!
# Proposition 4.1 after normalization, for varying coefficient classes

No identification of the class with a negative power is assumed. The tube
construction is an explicit additional input, as in PowerReduction.
-/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.FiberExpansion
attribute [local instance] OrderedCech.has_ext Cech.realModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000


namespace KT3
noncomputable section
variable {Y : TopCat.{0}} {I : Type} {U : I → Opens Y}
  [CompactSpace Y] [ConnectedSpace Y] [T2Space Y]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  {V : Submodule ℂ H} {G : Type} [AddCommGroup G]
  {F P Q Z K T : Type} [AddCommGroup F] [Module ℂ F]
  [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup K] [Module ℂ K]
  [AddCommGroup T] [Module ℂ T]
  {B W : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem general_obstruction (A : ComplexGeometry.Atlas Y) (hu : iSup U = ⊤)
    {d : ℕ} (e : Cech.Class Y ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {D : ℝ} (hD : Larger e.toLinearMap D)
    (N : Edges U Torus) (hN : Cech.Closed N)
    (edge : ℕ → Edges U Torus) (hc : ∀ n, Cech.Closed (edge n))
    (hne : ∀ n, Cech.classOf hu (edge n) (hc n) ≠ 0)
    (ν : ℕ → ℕ) (data : ∀ n, Leading.LaurentData A (edge n) N (ν n))
    (δ : ℕ → ℝ) (hd : ∀ n, 0 ≤ δ n) (ht : Tendsto δ atTop (𝓝 0))
    (hr : ∀ n, Residual U (transition (edge n)) ((data n).f 0) (δ n))
    (hs : ∀ n, 1 ≤ supNorm U ((data n).f 0))
    (toForm : EuclideanSpace ℝ (Fin d) →L[ℝ] H) (gauge : H → Cech.Class Y Torus)
    (hodge : ∀ x, gauge (toForm (e x)) = onClass Y turn x)
    (restrict : G →+ Cech.Class Y Torus)
    (extend : ∀ v ∈ V, ∃ g, restrict g = gauge v)
    (noExt : ∀ m : ℕ, 0 < m → ∀ g, restrict g ≠ m • Cech.classOf hu N hN)
    (r : HodgeRestriction F H P Q V) (S : ResidueDuality P Q Z K T r.classes)
    (construct : ∀ (k : ℕ) (η : ℕ → H), Tendsto η atTop (𝓝 0) →
      (∀ n, gauge (η n) = Cech.classOf hu (edge (n+k)) (hc (n+k))) →
      ∀ (L : OrthogonalLimit V η) (ξ : Z), Nonempty
        (TubeData B W L (S.serreY (S.residue ξ) (r.hodgeY L.v)))) :
    False := by
  obtain ⟨_,k,x,hx,he⟩ := DirectLimit.normalized_limit A hu e hD edge hc
    (fun n => (data n).f 0) δ hd ht (fun n => (data n).hol 0 (Nat.zero_le _)) hr hs hne
  let η := fun n => toForm (e (x n))
  have hη : Tendsto η atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_zero] using (toForm.continuous.tendsto 0).comp hx
  have eq (n : ℕ) : gauge (η n) = Cech.classOf hu (edge (n+k)) (hc (n+k)) :=
    (hodge _).trans (he n)
  obtain ⟨L⟩ := Leading.general_direction A hu hN restrict noExt V gauge extend hη
    (fun n => ⟨edge (n+k),hc _,ν _,⟨data (n+k)⟩,hne _,eq n⟩)
  exact residue_obstruction L r S (construct k η hη eq L)

end
end KT3
#print axioms KT3.general_obstruction
