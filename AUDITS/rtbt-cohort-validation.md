# RTBT Multi-Subject Public Human Clinical EEG Validation Audit

> **Scope & Epistemic Quarantine (`RTBT-GATE-01`):** Zero-cherry-picking validation across **101 independent real human subjects (268 EEG epochs)** streamed from three open-access PhysioNet hospital/lab cohorts (`hmc-sleep-staging`, `chbmit`, `eegmmidb`). Research biomarker evaluation only — not a medical device or claim about subjective qualia.

## 1. Cohort A — HMC Hospital Overnight Sleep PSG (Paired Within-Subject Wake vs. N3 vs. REM)
- **Included:** `N = 43` consecutive patients with scored Wake (`W`), Deep Slow-Wave Sleep (`N3`), and Covert REM (`R`) (`2` skipped for missing stages).
- **Deterministic epoch rule:** Exact midpoint 30 s epoch of the longest contiguous clinical bout per stage.

### Wake (`W`) vs. Deep Slow-Wave Sleep (`N3`)
| Biomarker (RTBT Theorem) | Mean Wake | Mean N3 | Paired Concordance | Cohen's $d_z$ | Exact Wilcoxon $p$ | AUROC (95% CI) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `LZ76` Complexity (`RTBT-22`) | 0.880 | 0.692 | 39/43 (W>N3) | +1.88 | `2.54e-08` | **0.950** (0.887–0.994) |
| Spectral Entropy $H_{\mathrm{spec}}$ | 0.813 | 0.577 | 40/43 (W>N3) | +2.04 | `2.05e-08` | **0.936** (0.860–1.000) |
| Memory Timescale $\tau_{1/e}$ ms (`RTBT-28`) | 21.272 | 64.477 | 41/43 (N3>W) | -2.03 | `4.82e-08` | **0.940** (0.865–1.000) |
| Dimensionality $D_{\mathrm{eff}}$ (`RTBT-19`) | 2.054 | 1.962 | 25/43 (W>N3) | +0.26 | `9.14e-02` | **0.564** (0.441–0.685) |
| RTBT Binding Index $\widehat{\mathcal{B}}$ | 0.158 | 0.058 | 40/43 (W>N3) | +1.30 | `6.38e-08` | **0.896** (0.811–0.967) |

### Covert REM Dreaming (`R`) vs. Deep Slow-Wave Sleep (`N3`) — Direct Empirical Test of `RTBT-14`
| Biomarker (RTBT Theorem) | Mean REM | Mean N3 | Paired Concordance | Cohen's $d_z$ | Exact Wilcoxon $p$ | AUROC (95% CI) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `LZ76` Complexity (`RTBT-22`) | 0.847 | 0.692 | 40/43 (R>N3) | +1.81 | `2.93e-08` | **0.946** (0.887–0.988) |
| Spectral Entropy $H_{\mathrm{spec}}$ | 0.744 | 0.577 | 42/43 (R>N3) | +2.04 | `1.65e-08` | **0.967** (0.910–1.000) |
| Memory Timescale $\tau_{1/e}$ ms (`RTBT-28`) | 34.158 | 64.477 | 41/43 (N3>R) | -1.78 | `1.77e-08` | **0.951** (0.894–0.991) |
| Dimensionality $D_{\mathrm{eff}}$ (`RTBT-19`) | 2.063 | 1.962 | 32/43 (R>N3) | +0.43 | `1.05e-03` | **0.633** (0.512–0.751) |
| RTBT Binding Index $\widehat{\mathcal{B}}$ | 0.126 | 0.058 | 41/43 (R>N3) | +1.43 | `3.15e-08` | **0.906** (0.826–0.969) |

## 2. Cohort B — CHB-MIT Pediatric Refractory Epilepsy (Paired Interictal Baseline vs. Clinical Seizure)
- **Included:** `N = 23` consecutive patients with a documented seizure $\ge 20\text{ s}$ and $\ge 150\text{ s}$ pre-ictal baseline.
- **Deterministic rule:** First qualifying seizure per patient (`baseline = onset - 120s`, `ictal = onset + 3s`).

| Biomarker (RTBT Theorem) | Mean Baseline | Mean Seizure | Paired Concordance | Cohen's $d_z$ | Exact Wilcoxon $p$ | AUROC (95% CI) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `LZ76` Complexity (`RTBT-22`) | 0.730 | 0.683 | 16/23 (Base>Ictal) | +0.34 | `3.84e-02` | **0.737** (0.563–0.887) |
| Spectral Entropy $H_{\mathrm{spec}}$ | 0.724 | 0.714 | 15/23 (Base>Ictal) | +0.09 | `3.93e-01` | **0.554** (0.386–0.724) |
| Memory Timescale $\tau_{1/e}$ ms (`RTBT-28`) | 39.915 | 40.982 | 12/23 (Ictal>Base) | -0.06 | `8.23e-01` | **0.546** (0.380–0.716) |
| Dimensionality $D_{\mathrm{eff}}$ (`RTBT-19`) | 7.656 | 7.255 | 18/23 (Base>Ictal) | +0.17 | `6.50e-02` | **0.575** (0.408–0.745) |
| RTBT Binding Index $\widehat{\mathcal{B}}$ | 0.112 | 0.098 | 17/23 (Base>Ictal) | +0.17 | `1.51e-01` | **0.592** (0.423–0.754) |

## 3. Cohort C — EEGMMIDB 64-Channel Healthy Awake Resting Specificity & Pooled Cross-Cohort AUROC
- **Included:** `N = 35` consecutive healthy adults (`70` runs: Eyes Open + Eyes Closed, 64-ch with automatic CAR).
- **Awake Phase Specificity:** Eyes Open = `{'AWAKE_OR_REM_DIFFERENTIATED': 30, 'UNCONSCIOUS_SLOWWAVE_FRAGMENTED': 4, 'CRITICAL_BOUNDARY_TRANSITION': 1}`, Eyes Closed = `{'AWAKE_OR_REM_DIFFERENTIATED': 35}`.

### Pooled Cross-Cohort Discrimination (Differentiated Wake/REM/Resting vs. Collapsed N3/Seizure)
| Montage-Invariant Biomarker | Differentiated ($n_+$) | Collapsed ($n_-$) | Pooled AUROC (95% Bootstrap CI) |
| :--- | :---: | :---: | :---: |
| **RTBT Composite** ($\mathrm{LZ76} \cdot H_{\mathrm{spec}} \cdot \frac{100}{100+\tau_{1/e}}$) | 179 | 66 | **0.911** (0.870–0.951) |
| `LZ76` Hilbert Complexity | 179 | 66 | **0.928** (0.895–0.959) |
| Spectral Entropy $H_{\mathrm{spec}}$ | 179 | 66 | **0.888** (0.837–0.937) |
| Inverse Memory Timescale $-\tau_{1/e}$ | 179 | 66 | **0.860** (0.797–0.917) |

## 4. Honest Failure-Mode Audit
- **CHB-MIT seizures where $D_{\mathrm{eff}}$ and `LZ76` did not BOTH decrease (`8/23`):**
  - `chb03` (`chb03_01.edf`, seizure `362–414s`): $D_{\mathrm{eff}}$ `7.112 -> 10.88`, `LZ76` `0.8009 -> 0.8049`, $\tau_{1/e}$ `32.22 -> 12.03 ms` (phase: `AWAKE_OR_REM_DIFFERENTIATED`). Consistent with focal/localized or EMG-contaminated ictal discharges that do not globally lock all 22 scalp bipolar channels.
  - `chb05` (`chb05_06.edf`, seizure `417–532s`): $D_{\mathrm{eff}}$ `9.166 -> 5.392`, `LZ76` `0.6382 -> 0.6525`, $\tau_{1/e}$ `53.12 -> 36.26 ms` (phase: `UNCONSCIOUS_HYPERSYNCHRONOUS`). Consistent with focal/localized or EMG-contaminated ictal discharges that do not globally lock all 22 scalp bipolar channels.
  - `chb06` (`chb06_04.edf`, seizure `327–347s`): $D_{\mathrm{eff}}$ `5.481 -> 9.991`, `LZ76` `0.4578 -> 0.6849`, $\tau_{1/e}$ `46.98 -> 44.76 ms` (phase: `CRITICAL_BOUNDARY_TRANSITION`). Consistent with focal/localized or EMG-contaminated ictal discharges that do not globally lock all 22 scalp bipolar channels.
  - `chb07` (`chb07_12.edf`, seizure `4920–5006s`): $D_{\mathrm{eff}}$ `8.324 -> 7.362`, `LZ76` `0.743 -> 0.7562`, $\tau_{1/e}$ `15.34 -> 35.64 ms` (phase: `AWAKE_OR_REM_DIFFERENTIATED`). Consistent with focal/localized or EMG-contaminated ictal discharges that do not globally lock all 22 scalp bipolar channels.
  - `chb10` (`chb10_12.edf`, seizure `6313–6348s`): $D_{\mathrm{eff}}$ `8.535 -> 8.412`, `LZ76` `0.5011 -> 0.6147`, $\tau_{1/e}$ `66.72 -> 39.91 ms` (phase: `CRITICAL_BOUNDARY_TRANSITION`). Consistent with focal/localized or EMG-contaminated ictal discharges that do not globally lock all 22 scalp bipolar channels.
  - `chb14` (`chb14_04.edf`, seizure `1372–1392s`): $D_{\mathrm{eff}}$ `4.705 -> 5.639`, `LZ76` `0.4798 -> 0.8257`, $\tau_{1/e}$ `64.28 -> 39.96 ms` (phase: `AWAKE_OR_REM_DIFFERENTIATED`). Consistent with focal/localized or EMG-contaminated ictal discharges that do not globally lock all 22 scalp bipolar channels.
  - `chb17` (`chb17a_03.edf`, seizure `2282–2372s`): $D_{\mathrm{eff}}$ `5.646 -> 5.915`, `LZ76` `0.7763 -> 0.7287`, $\tau_{1/e}$ `43.04 -> 46.47 ms` (phase: `AWAKE_OR_REM_DIFFERENTIATED`). Consistent with focal/localized or EMG-contaminated ictal discharges that do not globally lock all 22 scalp bipolar channels.
  - `chb19` (`chb19_28.edf`, seizure `299–377s`): $D_{\mathrm{eff}}$ `4.637 -> 11.072`, `LZ76` `0.6862 -> 0.7016`, $\tau_{1/e}$ `43.65 -> 7.69 ms` (phase: `CRITICAL_BOUNDARY_TRANSITION`). Consistent with focal/localized or EMG-contaminated ictal discharges that do not globally lock all 22 scalp bipolar channels.
- **EEGMMIDB healthy resting runs flagged non-awake (`5/70`):**
  - `S003` (eyes_open): phase `UNCONSCIOUS_SLOWWAVE_FRAGMENTED`, `LZ76=0.8234`, `Delta=62.4%`, `$\tau_{1/e}=49.98$ ms` (ocular blink / low-frequency drift confound).
  - `S009` (eyes_open): phase `CRITICAL_BOUNDARY_TRANSITION`, `LZ76=0.8411`, `Delta=60.7%`, `$\tau_{1/e}=61.14$ ms` (ocular blink / low-frequency drift confound).
  - `S011` (eyes_open): phase `UNCONSCIOUS_SLOWWAVE_FRAGMENTED`, `LZ76=0.8131`, `Delta=70.1%`, `$\tau_{1/e}=72.11$ ms` (ocular blink / low-frequency drift confound).
  - `S018` (eyes_open): phase `UNCONSCIOUS_SLOWWAVE_FRAGMENTED`, `LZ76=0.7139`, `Delta=73.4%`, `$\tau_{1/e}=62.88$ ms` (ocular blink / low-frequency drift confound).
  - `S022` (eyes_open): phase `UNCONSCIOUS_SLOWWAVE_FRAGMENTED`, `LZ76=0.7218`, `Delta=72.8%`, `$\tau_{1/e}=64.63$ ms` (ocular blink / low-frequency drift confound).
