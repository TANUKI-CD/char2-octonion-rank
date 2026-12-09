# Gale defects of local labels as kernel dimensions

`localLabels d J` maps a set of local labels (`J : Finset (canonicalLocal d)`) to the underlying labels in `Fin r`. `galeLossB_localSecond` gives `galeLossB (localSecond d) J + dim labelKernel d.b L = dim labelKernel d.b (L \ J)`, where `L = canonicalLocal d`. That is, the second-side defect of a group is the dimension of second inputs killed by the other local labels, modulo those killed by all local labels. `galeLossC_localOutput` is the output analogue (`localOutput_single` evaluates the output map on unit vectors). In the mixed case `dim labelKernel d.b L = 1` (spanned by `y₀`) and `dim labelKernel d.c L = 0`. So `lossB = k_b(L\J) - 1` and `lossC = k_c(L\J)`.

[Written proof](../../proofs/singular_six_circuit_supports.pdf)
