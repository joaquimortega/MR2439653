# Notebook: mistakes, clarifications and simplifications

Ortega-Cerdà, *Interpolating and sampling sequences in finite Riemann surfaces*, Bull. LMS 40 (2008). Draft: entries marked (paper) are calculations by hand, not yet proved in Lean.

- **N-01, error (paper).** (1.1), p. 877: a factor `1/π` is missing. With `φ = n log 1/(1-|z|²)` in the disc and `ρ = tanh(r/2)`, `∫ g_r i∂∂̄φ = πn log 1/(1-ρ²)`, while the critical value of `Σ g_r` is about
  `n log 1/(1-ρ²)`. Use `(i/π)∂∂̄φ`. It affects Theorems 1 and 16. Calculated by three readers, one of them before seeing the others.
- **N-02, clarification.** The sup and inf over all `z ∈ S` in (1.1) include the compact core of `S`; the paper only treats `z` near the boundary (p. 885). An averaging argument is needed.
