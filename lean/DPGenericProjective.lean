import DPGenericMatrix

/-! # §2.1. Passing to the product of projective linear systems -/
open Filter Set
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open scoped Topology Classical
set_option maxRecDepth 7000
set_option maxHeartbeats 1200000

namespace KT3.CI.DP.Down
noncomputable section
namespace Bertini
open Topology
open scoped LinearAlgebra.Projectivization
variable {m n : ℕ}


def ProjectiveImage (Ω : Set (Fin m → H n)) : Set (Fin m → ℙ ℂ (H n)) :=
  {P | ∃ A ∈ Ω, ∃ h : ∀ i, A i ≠ 0, ∀ i, Projectivization.mk ℂ (A i) (h i) = P i}

private abbrev NonzeroRows (m n : ℕ) := Fin m → {v : H n // v ≠ 0}

private def rawRows : NonzeroRows m n → (Fin m → H n) :=
  Pi.map fun _ => Subtype.val

private def projectRows : NonzeroRows m n → (Fin m → ℙ ℂ (H n)) :=
  Pi.map fun _ => Projectivization.mk' ℂ

private theorem quotient_rows : IsOpenQuotientMap (projectRows (m := m) (n := n)) :=
  IsOpenQuotientMap.piMap fun _ => Projectivization.isOpenQuotientMap_mk'

private theorem raw_open : IsOpenMap (rawRows (m := m) (n := n)) := by
  have h : IsOpen {v : H n | v ≠ 0} := isOpen_ne
  exact IsOpenMap.piMap (fun _ => h.isOpenMap_subtypeVal) (Set.toFinite _)

private theorem projective_eq (Ω : Set (Fin m → H n)) :
    ProjectiveImage Ω = projectRows '' (rawRows ⁻¹' Ω) := by
  ext P
  constructor
  · rintro ⟨A,hA,h,e⟩
    exact ⟨fun i => ⟨A i,h i⟩,hA,funext e⟩
  rintro ⟨A,hA,rfl⟩
  exact ⟨rawRows A,hA,fun i => (A i).property,fun _ => rfl⟩

theorem projective_open {Ω : Set (Fin m → H n)} (ho : IsOpen Ω) :
    IsOpen (ProjectiveImage Ω) := by
  rw [projective_eq]
  have hc : Continuous (rawRows (m := m) (n := n)) :=
    Continuous.piMap fun _ => continuous_subtypeVal
  exact quotient_rows.isOpenMap _ (ho.preimage hc)

theorem projective_dense {Ω : Set (Fin m → H n)} (hd : Dense Ω) :
    Dense (ProjectiveImage Ω) := by
  rw [projective_eq]
  exact quotient_rows.surjective.denseRange.dense_of_mapsTo quotient_rows.continuous
    (hd.preimage raw_open) (mapsTo_image _ _)

end Bertini
end
end KT3.CI.DP.Down
#print axioms KT3.CI.DP.Down.Bertini.projective_open
#print axioms KT3.CI.DP.Down.Bertini.projective_dense
