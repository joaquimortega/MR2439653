# Notebook: mistakes, clarifications and simplifications

Ortega-Cerdà, *Interpolating and sampling sequences in finite Riemann surfaces*, Bull. LMS 40 (2008). Draft: entries marked (paper) are calculations by hand, not yet proved in Lean.

- **N-01, error (paper).** (1.1), p. 877: a factor `1/π` is missing. With `φ = n log 1/(1-|z|²)` in the disc and `ρ = tanh(r/2)`, `∫ g_r i∂∂̄φ = πn log 1/(1-ρ²)`, while the critical value of `Σ g_r` is about
  `n log 1/(1-ρ²)`. Use `(i/π)∂∂̄φ`. It affects Theorems 1 and 16. Calculated by three readers, one of them before seeing the others.
- **N-02, clarification.** The sup and inf over all `z ∈ S` in (1.1) include the compact core of `S`; the paper only treats `z` near the boundary (p. 885). An averaging argument is needed.
- **N-03, error (paper).** p. 885: "`sup_{w ∈ D(z,r)} |g_r(z,w) - g(z,w)| → 0` as `z` approaches the boundary" is false for fixed `r`: in the disc the difference is the constant `-log tanh(r/2)`. It tends to `0` as `r → ∞`.
  The remark is not used in the proof of Theorem 1.
- **N-04, gap (paper).** Proof of Theorem 17: Lemma 3 only gives sup bounds; an `L^p` bound of the same operator is needed.
- **N-05, gap (paper).** Proof of Theorem 17: the function of Lemma 5 for the natural weight is not in `A^p_φ`; use the weight `(φ - (1+ε')φ₀)/p`.
