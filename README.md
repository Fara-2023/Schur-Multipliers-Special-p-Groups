# Schur multipliers and non-abelian tensor and exterior squares of special p-groups

**Farangis Johari and Peyman Niroomand**

Computational supplement to the manuscript of the same title. This repository contains the seven GAP programs reproduced in Appendix A, the Jupyter notebook for running Tables 1–7, reference output logs, and scripts for checking the computed data. The exhaustive computations concern all 79 special groups of orders 3^5, 3^6 and 5^5, together with additional named examples and covering groups.

## Files

- [`Schur_7_GAP_Run_All.ipynb`](Schur_7_GAP_Run_All.ipynb): notebook with all seven embedded GAP programs.
- [`GAP_programs/`](GAP_programs/): original standalone GAP files, one per table.
- [`results/`](results/): recorded reference GAP logs (Tables 1–7), preserved unchanged.
- [`verification/`](verification/): finite-field formula checks and timing-independent comparison of runs.
- `run_all.py`: command-line runner for the notebook; `SHA256SUMS.txt`: hashes of original programs and reference logs.

## Run on GitHub

In the repository, open **Actions → Run GAP tables → Run workflow**, select `full` (all tables) or `quick` (smoke test), and start the workflow. The workflow is configured to install GAP 4.16.1, build ANUPQ, execute the notebook code and, in full mode, check the formulas and compare the new logs with the reference logs. The generated files are available under **Artifacts** on the workflow run page. GitHub's notebook viewer itself does not execute code. The workflow must be enabled and tested on GitHub after upload.

## Run locally

Install [GAP](https://www.gap-system.org/install/) with the following reference versions:

| Software | Version |
| --- | --- |
| GAP | 4.16.1 |
| SmallGrp | 1.7.0 |
| Polycyclic | 2.18 |
| HAP | 1.78 |
| ANUPQ | 3.3.3 |
| AutPGrp | 1.12.0 |

With Python 3 and Jupyter installed, open the notebook and choose **Run All Cells**. Alternatively, from the repository root use Python alone (no Jupyter dependency for this command):

```bash
python run_all.py --mode quick
python run_all.py --mode full
```

If GAP is not on `PATH`, set `GAP_EXECUTABLE` to its executable path. The new logs are written to `Schur_7_GAP_results/`; the reference logs are not overwritten. Valid completed runs may be reused. The reference computation took about 50 minutes on the original machine; timings vary. To run a standalone program, for example:

```bash
gap -A -q GAP_programs/Table1.g > Table1.log
```

## Check the results

The verification scripts use Python's standard library only:

```bash
python verification/linear_algebra_check.py results/Table3.log
python verification/linear_algebra_check.py Schur_7_GAP_results/Table3.log
python verification/compare_runs.py results Schur_7_GAP_results
```

The first command checks the archived data without running GAP. The second checks newly generated data; the third compares the recorded computational facts (excluding timing fields). A difference is reported rather than silently accepted. Different GAP or package versions may produce different representations of the same group; inspect any reported differences. These finite computational checks support the results in the manuscript and are not proofs of its general theorems.
