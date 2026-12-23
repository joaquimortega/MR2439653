# Vendored code

The 44 files below are the import closure of `OrtegaCerdaMultipliers/Theorem2.lean`, copied from the project MR1949832
([repository](https://github.com/joaquimortega/MR1949832)), commit `dfa122bccafff335d0ea82fe6f6cac19ef0320ae`, Apache 2.0, author Joaquim Ortega-Cerdà.
They were written for Lean v4.36.0; here they are ported to v4.37.0-rc2. The first commit holds them unchanged.

- `OrtegaCerdaMultipliers/Defs.lean`
- `OrtegaCerdaMultipliers/Doubling/Abstract.lean`
- `OrtegaCerdaMultipliers/Doubling/AbstractBase.lean`
- `OrtegaCerdaMultipliers/Doubling/Export.lean`
- `OrtegaCerdaMultipliers/Doubling/HypDisc.lean`
- `OrtegaCerdaMultipliers/Doubling/Line.lean`
- `OrtegaCerdaMultipliers/Doubling/Plane.lean`
- `OrtegaCerdaMultipliers/Doubling/Quant.lean`
- `OrtegaCerdaMultipliers/Doubling/Uniform.lean`
- `OrtegaCerdaMultipliers/Foundations/Basic.lean`
- `OrtegaCerdaMultipliers/Foundations/DiscGeometry.lean`
- `OrtegaCerdaMultipliers/Foundations/Hyperbolic.lean`
- `OrtegaCerdaMultipliers/Foundations/HyperbolicExtra.lean`
- `OrtegaCerdaMultipliers/Foundations/Polar.lean`
- `OrtegaCerdaMultipliers/Foundations/Pompeiu.lean`
- `OrtegaCerdaMultipliers/Foundations/Separated.lean`
- `OrtegaCerdaMultipliers/Foundations/Wirtinger.lean`
- `OrtegaCerdaMultipliers/LogModulus.lean`
- `OrtegaCerdaMultipliers/LogModulusWeak.lean`
- `OrtegaCerdaMultipliers/ModelKernels.lean`
- `OrtegaCerdaMultipliers/ModelKernelsBase.lean`
- `OrtegaCerdaMultipliers/Multiplier/Assembly.lean`
- `OrtegaCerdaMultipliers/Multiplier/Basic.lean`
- `OrtegaCerdaMultipliers/Multiplier/CellBounds.lean`
- `OrtegaCerdaMultipliers/Multiplier/Cells.lean`
- `OrtegaCerdaMultipliers/Multiplier/Defs.lean`
- `OrtegaCerdaMultipliers/Multiplier/Estimates.lean`
- `OrtegaCerdaMultipliers/Multiplier/Kernel.lean`
- `OrtegaCerdaMultipliers/Multiplier/NearField.lean`
- `OrtegaCerdaMultipliers/Multiplier/Nodes.lean`
- `OrtegaCerdaMultipliers/Multiplier/Potential.lean`
- `OrtegaCerdaMultipliers/Multiplier/Theorem4.lean`
- `OrtegaCerdaMultipliers/Partition/Cayley.lean`
- `OrtegaCerdaMultipliers/Partition/Lemma4.lean`
- `OrtegaCerdaMultipliers/Partition/LineCuts.lean`
- `OrtegaCerdaMultipliers/Partition/Rectangles.lean`
- `OrtegaCerdaMultipliers/Potential/Fundamental.lean`
- `OrtegaCerdaMultipliers/Potential/Local.lean`
- `OrtegaCerdaMultipliers/Potential/Radial.lean`
- `OrtegaCerdaMultipliers/Potential/Weyl.lean`
- `OrtegaCerdaMultipliers/Quadrature.lean`
- `OrtegaCerdaMultipliers/Regularization.lean`
- `OrtegaCerdaMultipliers/SeveralMultipliers.lean`
- `OrtegaCerdaMultipliers/Theorem2.lean`

## Changes made in the port
Module headers (`module`, `public import`, `@[expose] public section`); numeric projections `.1`/`.2` replaced by the named ones (new linter);
two renamed lemmas (`Real.exp_natCast_mul`, `MeasurableEmbedding.subtypeVal`). No statement or definition changed as a term: the only textual
changes in them are `.1`/`.2` to `.val`/`.property` in `HDisc.isOpen_iff_hypDist` and in the `MetricSpace HDisc` instance.
