# Benchmarks

`lake exe sos-bench` times the floating-point SDP solver.

- `sos-bench kernels [n ...]`: dense kernels (products, Cholesky, inverse).
- `sos-bench one FILE REPS`: one problem, solved repeatedly.
- `sos-bench corpus DIR`: every `.sdp` file in `DIR`.

`problems/` holds the semidefinite programs that the test suite's searches
produced, in the text format of `SOS.Numeric.SDPText`.
