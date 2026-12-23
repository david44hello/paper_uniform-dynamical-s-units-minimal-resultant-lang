# Cryptographic Timestamp Proof — paper_uniform-dynamical-s-units-minimal-resultant-lang (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_uniform-dynamical-s-units-minimal-resultant-lang (v3)`
- **Proof Package Generated:** `2026-12-23 15:30:37 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `e23dcc524e123f52ae36df77177259af51a912494fa030e9dd877ca99bbd3bda`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 15:30:36 UTC** (signed by DigiCert, serial `0x206DEA0FC511737F8A6535648B602C10`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 15:30 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `uniform_dynamical_s_units_minimal_resultant_lang_v3_frozen.pdf` | 977,387 | `91e46b476355bbcd2c517f1041acf773b881dad2a093173ae5032c133924812b` |
| `uniform_dynamical_s_units_minimal_resultant_lang_v3_source.zip` | 41,484 | `f05a4b809597ee14d2a428e8d049841334149fdde1b69ebd2f344036c61dd454` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `e23dcc524e123f52ae36df77177259af51a912494fa030e9dd877ca99bbd3bda`) at **`2026-12-23 15:30:36 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `uniform_dynamical_s_units_minimal_resultant_lang_v3_frozen.pdf.tsr` certifies `uniform_dynamical_s_units_minimal_resultant_lang_v3_frozen.pdf` (SHA-256 `91e46b476355bbcd2c517f1041acf773b881dad2a093173ae5032c133924812b`) at **`2026-12-23 15:30:36 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `e23dcc524e123f52ae36df77177259af51a912494fa030e9dd877ca99bbd3bda`) — **Pending Bitcoin confirmation — submitted 2026-12-23 15:30 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `uniform_dynamical_s_units_minimal_resultant_lang_v3_frozen.pdf.ots` certifies `uniform_dynamical_s_units_minimal_resultant_lang_v3_frozen.pdf` (SHA-256 `91e46b476355bbcd2c517f1041acf773b881dad2a093173ae5032c133924812b`) — **Pending Bitcoin confirmation — submitted 2026-12-23 15:30 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25570603
- **GitHub:** https://github.com/david44hello/paper_uniform-dynamical-s-units-minimal-resultant-lang/tree/v3
- **Wayback Machine** (`https://zenodo.org/records/25570603`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_uniform-dynamical-s-units-minimal-resultant-lang/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_uniform-dynamical-s-units-minimal-resultant-lang`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_uniform-dynamical-s-units-minimal-resultant-lang (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `uniform_dynamical_s_units_minimal_resultant_lang_v3_frozen.pdf` and `uniform_dynamical_s_units_minimal_resultant_lang_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
