# A sharp circuit lower bound on a seven-input Boolean interval

[Manuscript PDF](interval.pdf) and [LaTeX source](interval.tex). This is the manuscript draft. Its bundled replay of the full sixteen-value profile is in progress.

## Formal statements

| Claim | Lean declaration |
| --- | --- |
| There are 524,288 completions between the endpoints | `IntervalCount.count` |
| Every completion costs at least eight binary gates, even with free complements | `WholeInterval.binary_lower` |
| The physical minimum over all completions is eight | `WholeInterval.optimum` |
| Each of the 16 distinguished completions has its stated exact size | `CompleteProfile.exact_all` |

The two original endpoint sources are the versions from [PR #120215](https://github.com/open-goat/pequalnp-proofs/pull/120215) and [PR #121145](https://github.com/open-goat/pequalnp-proofs/pull/121145). The replay script pins their Git blob IDs. It checks local copies by hash or fetches the exact blobs from GitHub. Lean compiles each in a temporary directory.

## Replay

Use an OpenGoat checkout at commit `00e021a77f81dbd8c0865399b97751aaadfd722b`, its Lean 4.36.0 toolchain, and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Build the `PEqualNP.Defs` module and install the pinned dependencies in that checkout first. A clean replay compiles the two endpoint modules, generates certificates, and checks the theorem and axiom reports. It may take several minutes or longer, especially the full 16-function profile.

From the maths workspace, with `lake` available on `PATH`:

```sh
python3 research/circuit-complexity/interval/replay.py pequalnp-proofs/lean
```

Append `--headline` to replay `IntervalHeadline.count`, `IntervalHeadline.binary_lower`, and `IntervalHeadline.sharp` independently of the complete profile. This path uses the exact two endpoint blobs and the same sampled rows as the manuscript. It checks the eight-gate construction directly.

When using the standalone artifact, pass its source directory with `--family family`. The interval driver requires a built clone of the pinned Lean project. It keeps generated proof files and compiled objects in temporary directories. From the artifact root:

```sh
python3 interval/replay.py /path/to/pequalnp-proofs/lean --family family
```

The finite searches propose certificates. The Lean checker establishes the exclusions. For the original family formulas and additional experiments, see `pnp-work/family/README.md` in the workspace.
