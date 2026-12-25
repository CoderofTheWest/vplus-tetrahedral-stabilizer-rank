# Gate 1 — Priority Kill Gate Report

- **Checked at (UTC):** `2026-12-25T16:26:53Z` – `2026-12-25T16:28:46Z` (`2026-12-25 08:26–08:28 PST`)
- **Window audited:** `2026-12-16` through `2026-12-25` (post-`arXiv:2612.26983v1`)
- **Verdict:** **CLEAR** (proceed to Gate 2)

---

## 1. Input Anchor Integrity Verification (SHA-256)

All 11 read-only input anchors under `/Users/chrishunt/Claude-COTW/projects/on-device-research-lab/missions/p-vs-np/` were hashed via `shasum -a 256` and matched the handoff manifest byte-for-byte (`11/11 MATCH`):

| File | SHA-256 | Match |
|---|---|---|
| `probe_tang_prop6/REPORT.md` | `e76d438187e970c8184c3108348347607fe90d76c3744426e29a1f4f42f4b5f6` | MATCH |
| `probe_tang_prop6/arxiv_2612_26983v1.html` | `9e5477d40fbd3b506fa1f21e03f448c38f232743d59e68110cb0066c4bea135d` | MATCH |
| `probe_tang_prop6/arxiv_2612_26983v1_clean.txt` | `9b3d4f6c3105d8548a8c3ec07079c5b6ebc08a32acfe200474388e3de08a331e` | MATCH |
| `probe_tang_prop6/audit_and_sweep.py` | `656f5db07564a13850778bb4ef3bd4e6ad3d50072be88f4c8db8f78f643f6128` | MATCH |
| `probe_tang_prop6/exact_lp_check.py` | `e717280c9a86699c741e9527162b27b1a19a7ff4114ec61f625efe06518cddb3` | MATCH |
| `probe_tang_prop6/check_exact_lp_and_prop7.py` | `83367d061e3f387819cad0185ba79673c774592b40ead4b8fca9289a45bc344a` | MATCH |
| `probe_tang_prop6/verify_vplus_breakthrough.py` | `1fa734a180a9d85551c3d8b2585dd0a84e0f0c0f4668bbfbd8a46c17f8d054e3` | MATCH |
| `probe_tang_prop6/certify_vplus_clean.py` | `6abaadeb75f8407233bd1f9a37a3f875dee92c6915056d79579ebc9b83700e14` | MATCH |
| `probe_tang_prop6/certify_vplus_fast.py` | `2386e6e93770e84b458441842288c6fc6fdb8bba1b5393f6e18f0fc4abe86551` | MATCH |
| `phase2_audit/release_bundle/norrell_product_family.tex` | `58b1986e9f0b941e91c5669e8cfdb81c892e330191d17b5cdbbaa4d4f6dff4fe` | MATCH |
| `audit_norrell_r2/paper/norrell_r2_poisson_recursion.tex` | `df2171aa187d94cdea75057a66b6aad03a1e943a077b6bf2c1e48b289da83382` | MATCH |

---

## 2. Live Queries & Findings

### 2.1 `arXiv:2612.26983` Status (Tang, Zhu, Bai, Wang)
- **Endpoint queried:** `https://arxiv.org/abs/2612.26983`
- **Observed state:** Remains strictly **`[v1] Wed, 16 Dec 2026 17:14:26 UTC (45 KB)`**. No `v2` revision posted.
- **Author companion check:** Queried `export.arxiv.org/api/query` for `au:Tang`, `au:Zhu_C`, `au:Bai_G`, `au:Wang_X` combined with `stabilizer OR magic OR qutrit` (submitted/updated since Dec 2026). Zero follow-up or companion preprints by the authors.

### 2.2 Live `unitaryfoundation/stabrank` GitHub Activity
- **Endpoints queried:**
  - `https://api.github.com/repos/unitaryfoundation/stabrank/pulls?state=all&per_page=15`
  - `https://api.github.com/repos/unitaryfoundation/stabrank/commits?per_page=10`
  - `https://api.github.com/repos/unitaryfoundation/stabrank/pulls/247`
  - `https://api.github.com/repos/unitaryfoundation/stabrank/issues?state=all&per_page=10`
- **Observed state:**
  - Latest commit on `main`: `67074d60` (`2026-12-23T21:45:08Z`, `Rebuild the site with qubit_H-m10-lower-11 (#248)`).
  - PRs beyond `#247`: `#248`, `#249`, `#250` (all merged `2026-12-23`, all raising lower bounds on `qubit_H` for `m=9, 10` to `11`).
  - Open PR `#247` (`Measure the board against the exponents published since October`, `2026-12-23T17:46:30Z`) lists `Norrell -> 0.3899`, `H3 -> 0.4189`, `T3 -> 0.4710` from `arXiv:2612.26983v1`, and explicitly notes: *"I took the values from the papers and did not check the proofs."*
  - PR `#241` (`2026-12-23`, merged) added small finite-copy upper witnesses for `H3` (`m=7 -> 32`, `m=8 -> 48`) and `T3` (`m=7 -> 54`, `m=8 -> 81`), none of which beat `0.4189` (since $\log_3(48)/8 \approx 0.4407$).
  - Zero PRs, commits, or issues improving `H_3` below `0.418896`, applying Section 3 interpolation to `V_+`, noting pure-product closure of Prop. 6, or proving pair-code seeding obstructions.

### 2.3 arXiv (`quant-ph`, `cs.CC`, `math.CO`) — Dec 16 to Dec 25, 2026
- **Queries run via `export.arxiv.org/api/query`:**
  1. `all:"stabilizer rank"` (top 20 by `submittedDate desc`)
  2. `all:qutrit AND (all:stabilizer OR all:magic)` (top 15 by `submittedDate desc`)
  3. `(cat:quant-ph OR cat:cs.CC OR cat:math.CO) AND (all:"stabilizer rank" OR all:"magic state" OR all:"stabilizer decomposition")` (top 20 by `submittedDate desc`)
  4. `all:Norrell AND all:qutrit` (top 10)
- **Observed state:**
  - The newest arXiv submission matching `"stabilizer rank"` is still **`2612.26983v1`** (`2026-12-16T17:14:26Z`).
  - The only qutrit stabilizer/magic paper after Dec 16 is `2612.40885v1` (`2026-12-24`, *Gate range controls code distance in diagonal AME stitching* — unrelated).
  - Other `quant-ph` magic/stabilizer papers between Dec 17 and Dec 24 (`2612.28012`, `2612.28871`, `2612.30073`, `2612.35651`, `2612.37575`, `2612.38797`, `2612.41007`, `2612.41419`) cover fault-tolerant architectures, GKP, RHG lattice, QPE FeMoco, and quantum obfuscation — zero overlap with qutrit stabilizer rank upper bounds.
  - `all:Norrell AND all:qutrit` returned only `2605.28586v1` (Labib & Russo, May 2026).

### 2.4 Zenodo & GitHub Public Search — Dec 16 to Dec 25, 2026
- **Zenodo REST API queries (`zenodo.org/api/records`, `sort=mostrecent`):**
  1. `q="stabilizer rank"` (top 15) — inspected descriptions of all Dec 17–25 records:
     - `10.5281/zenodo.25472746` (Ma & Liu, Dec 20): exact qubit $|T\rangle^{\otimes 5,6}$ ranks & prime-qudit **lower bounds** (unrelated).
     - `10.5281/zenodo.25487445` (Ma & Liu, Dec 20): border-rank stability dichotomy in Strassen's spectrum (unrelated).
     - `10.5281/zenodo.25488485` (Cao / Buchou Quantum Archive, Dec 21): approximate stabilizer rank & shallow-circuit Clifford complexity (unrelated).
     - `10.5281/zenodo.25366000` & `25321647` (Coglib Research Group, Dec 17–18): approximate stabilizer rank lower bounds & Floquet complexity (unrelated).
     - `10.5281/zenodo.25335759` (Zhong, Dec 17): exact magic-state conversion & geometric lower-bound hypotheses (unrelated).
  2. `q=qutrit+stabilizer` (top 15) — all Dec 24–25 records unrelated (Hall plane arcs, Frobenius structures, ququint mana, Hayden-Preskill, Kitaev quantum double, etc.).
  3. `q=Norrell`, `q=2612.26983`, `q=0.418896`, `q=parity-even+qutrit` — zero relevant QIT hits.
- **GitHub Repository Search (`api.github.com/search/repositories`):**
  - `q="stabilizer rank" qutrit` and `q=2612.26983 OR "H_3" stabilizer OR Norrell qutrit` returned zero repos addressing `H_3 < 0.418896`, `V_+` projective-line interpolation, or Tang Prop. 6 pair-code obstructions (only earlier/prior repos: `HMarcusWH/norrell-stabilizer-rank` [Chris Hunt's prior Norrell product family repo], `rajvardhan270/qudit-stabilizer-rank` [Nov 28, lower bounds], `harishsg993010/infinity-machine-output` [Nov 1], `dring-05/qutrit-t3-structural-obstructions` [Sep 14]).
- **Web search (`search_web`):** 4 queries covering `2612.26983`, `H_3` / `Norrell` / `0.418896` / `0.398`, `site:arxiv.org`, and `site:zenodo.org` confirmed no additional competing preprints or blog posts.

---

## 3. Binary Gate 1 Call & Scope Note

- **GATE 1 CALL: CLEAR.** No published preprint, arXiv revision, Zenodo archive, or public GitHub repository/PR posted between `2026-12-16` and `2026-12-25` improves the qutrit $|H_3\rangle$ / $\operatorname{Sym}^n(V_+)$ stabilizer-rank exponent below Tang et al.'s `0.418896`, applies Tang et al.'s Section 3 projective-line interpolation to $V_+$, proves pure-product closure of Tang Prop. 6, or proves the pair-code seeding obstruction on Tang Prop. 6.
- **Honest scope caveat:** This priority check audited public arXiv, Zenodo, GitHub, and indexed web results as of `2026-12-25T16:28Z`. It cannot see private drafts, unindexed preprints, or bot-gated platforms (e.g., Hexagon or ResearchGate).
