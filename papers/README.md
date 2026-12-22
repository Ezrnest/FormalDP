# Reference manuscripts

T. Tony Cai and Yicheng Li are the authors of all three papers. The theorem numbers and page links in [FormalDP](../README.md) refer to the copies here.

| Manuscript | Files | Version |
|---|---|---|
| Exact Asymptotic Efficiency under zCDP: Diameter-Constrained Information Geometry | [Paper](zcdp/CDP_Cons.pdf) · [Supplement](zcdp/Supp_CDP_Cons.pdf) | 26 and 68 pages. [arXiv:2609.16895](https://arxiv.org/abs/2609.16895) |
| Exact Asymptotic Efficiency under Differential Privacy | [Combined preprint](dp/Efficiency_under_DP.pdf) | [arXiv:2612.34285](https://arxiv.org/abs/2612.34285) · The bundled manuscript is dated December 21, 2026 and has 73 pages. [Supplementary material](dp/Efficiency_under_DP.pdf#page=27) begins on page 27. |
| Fisher Information Contraction and van Trees Inequalities for Fully Interactive Private Federated Estimation | [Paper with appendices](van-trees/FedVanTrees_main.pdf) | 36 pages. This revision uses a centered pointwise sub-Gaussian condition for both functional designs. [arXiv:2605.19813v2](https://arxiv.org/abs/2605.19813v2) appeared under the title *A Van Trees Lower Bound for Fully Interactive Differentially Private Federated Learning*. The theorem numbers in this repository follow the bundled PDF. |

Keep both zCDP files together under their original names for cross-document links. Some PDF viewers disable links to local files.

## Verification

See the [theorem map](../notes/theorem-map.md) for the comparison with the Lean statements. From this directory, run `shasum -a 256 -c SHA256SUMS` to verify the exact PDF copies. A PDF hash identifies a file. The TeX source comparison and the Lean proof audit are separate checks.

## Attribution and rights

Cite the authors and the corresponding paper when using their results. The repository's Apache-2.0 software license excludes these PDFs. The authors and other applicable rightsholders retain their rights in the manuscripts.
