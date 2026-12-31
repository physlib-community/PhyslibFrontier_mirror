Done: QFT/PairAction, QFT/TotalCharge and QFT/PairChannel now cover the symmetry subgroup of a pair scattering block, external-state invariance, the additive Lie homomorphism, the complex symmetry algebra and conjugation stability. Use the local LieRing.ofAssociativeRing instance as in SymmetryAlgebra. Existing IsDiagonal connects commutation to allowed charges.

Done: QFT/TotalCharge/TranslationCentralizer gives span invariance, infinitesimal and finite covariance, and the momentum block criterion for complete external states.

Done: QFT/MomentumSector/Basic and QFT/IsLorentzCovariant/Basic include the external-state criteria and relate operator covariance to transport of sharp states, with orbit multiplicities, selection rules and centralizer invariance for group actions.

Done: QFT/MomentumSector/SectorAction defines Weinberg's b(p) (`sectorAction`) as a Lie hom from the translation centralizer to operators on the sector. It also shows that conserved momentum components act as scalars, that the total charge on sharp pairs is b(p) ⊗ 1 + 1 ⊗ b(k), and that a symmetry is fixed by its b on the incoming sectors, and is a scalar on a rank one sector. QFT/MomentumSector/Basic shows that nondegenerate (rank one) incoming momenta give an abelian centralizer with sharp kets as eigenstates (proved there without `sectorAction`, since the statements don't mention it). In docs, write `sectorAction p Q`, not `b(p)`, except as Weinberg's name.

Done: QFT/IsLorentzCovariant/SectorEquiv has `sectorEquiv` (U g between sectors), the covariance b(Λp)(U Q U⁻¹) = e b(p) e⁻¹, and similarity of b along an orbit for internal symmetries. QFT/IsLorentzCovariant/LittleGroupRepresentation has `littleGroupRepresentation` on a sector (stabilizer comap Λ), little group conjugation of b(p), and commutation of internal b(p) with the little group.

Next steps:
1. Elastic scattering between sectors: express commutation of S with total charge as S intertwining b(p) ⊗ 1 + 1 ⊗ b(k) with b(p') ⊗ 1 + 1 ⊗ b(k') on the pair sectors (needs projections or bras onto sectors).
2. Abelian charges on a mass shell: a charge conserved in all elastic scattering on a shell with d ≥ 2 is affine in momentum (the converse of `affine_mem_allowedCharges`). This needs a regularity assumption, for example continuity or smoothness.
3. Finite multiplicity and Hermiticity, giving a compact semisimple plus abelian decomposition of the image of b(p). Then show that the semisimple part does not depend on p.
4. Generators that do not commute with P (Weinberg's A_α), then the full Coleman–Mandula splitting. The graded (Haag–Łopuszański–Sohnius) extension is separate.

The representation and its application lemma live in QFT/TotalCharge/LieHom, imported by SymmetryAlgebra.

Organization: results built from `IsLorentzCovariant` go under QFT/IsLorentzCovariant/ (it builds on momentum sectors, so it is the more downstream parent). Cite Mandula's open-access Scholarpedia article [ref: mandula2015_scholarpedia] alongside Weinberg Vol. III.
