# Lazyfill pull request review

The pilot covers open, non-draft PRs targeting `gametheoryinlean/EconCSLib`'s
`main`. Wait for CI and the [Lazyfill](https://github.com/apps/lazyfill)
comment. The **Lazyfill / review** check records both the review outcome and
the human decision on that head commit. Merging is always a separate action.

| Outcome after CI | Human step | Check |
| --- | --- | --- |
| All seven rubrics approve | Confirm the current commit | Pending until confirmed |
| Protected files or an explicit unresolved question | Decide the PR manually | Pending until confirmed, labeled as an exception |
| A block or request for changes | Address the findings and push a revision | Failing even with human approval |
| Incomplete report, timeout or missing evidence | Investigate the reviewer | No passing result |

A change request takes precedence over uncertainty. Protected paths include
workflow, build, policy, governance and review tooling, including renamed
files. See `PROTECTED_FILES` and `PROTECTED_PREFIXES` in the
[publisher](../../scripts/lazyfill.py). These PRs skip automatic model review.

## Reading a review

The layout follows [Tau Ceti Review](https://github.com/TauCetiProject/TauCetiReview).
Lazyfill posts one scoreboard comment per reviewed commit. Its heading gives
the AI outcome for the linked diff, and its table shows each rubric, its
state and a one-line summary. Follow the file links to the reviewed commit.
Longer summaries of approved rubrics appear under **Full review notes**. An
early block leaves later rubrics marked **skipped**.

Every rubric that is not approved also gets its own review thread under
**Files changed**, attached to a changed file that its findings name, or to
the first changed file otherwise. The thread holds the full summary and each
finding with its evidence and suggested fix. The state in the table links to
it. Discuss a finding in its thread, and resolve the thread when it is
settled. Lazyfill does not answer replies or reopen a rubric on request. A
new commit gets a fresh review with a new scoreboard and new threads.

The comment and threads record the review as published. Check
**Lazyfill / review** for the current maintainer decision.

### Scope

Does the change serve a clear mathematical or maintenance goal within the
project's remit?

### Correctness

Do the definitions, hypotheses and conclusions express the intended
mathematics, including boundary cases?

### Architecture

Do module placement, imports and public interfaces respect the library's
dependency rules and opt-in boundaries?

### Reuse

Can an existing Mathlib or EconCSLib definition, instance or lemma do the
same job?

### API design

Are names, assumptions and characteristic lemmas suitable for downstream use?

### Proof quality

Are the proofs readable, robust and factored into useful steps?

### Documentation

Do comments, references and knowledge nodes accurately describe the Lean
statements and distinguish proved results from open questions?

## Supplemental notes on protected PRs

After Lazyfill posts the maintainer-only notice, a maintainer may supply an
independent AI review as a separate conversation comment. The comment names
the model and links to the reviewed diff. It has no verdict, creates no
review threads and leaves **Lazyfill / review** unchanged. Use the original
notice for confirmation.

The trusted listener can send a separate signed `lazyfill-review-v2` dispatch.
Use exactly `number`, `head`, `base`, `intent` and `supplement` before adding
the usual signature. Bind the identity to the revision and description
under review. The `supplement` object contains only these fields.

- `model` gives the model name supplied by the maintainer, such as
  `Claude Fable 5.2`. The publisher cannot independently verify attribution.
- `notes` maps each of `scope`, `correctness`, `architecture`, `reuse`,
  `api-design`, `proof-quality` and `documentation` to a nonempty plain-text
  note. Include concrete locations and any limits on verification. Check
  the notes for private material before signing.

Preview an unsigned payload locally with
`scripts.lazyfill.supplement_body(payload)[1]`. Keep the signing key with
the listener and send only the reviewed payload through its existing dispatch
function. The publisher checks CI, protected paths, the App's protected
check and its original comment. Retries keep the first supplement per PR,
head and description. Confirm delivery on the PR itself. A new commit or
edited description requires a fresh review.

## How to confirm

- **Another contributor's PR** — Use GitHub's **Approve** on the current
  commit. One human with the current Maintain or Admin role suffices.
  Lazyfill requests a review only from `lyw-ops` when a decision is needed.
  A dismissal or subsequent request for changes replaces that reviewer's
  approval. Ordinary comments have no effect.
- **A PR by lyw-ops** — GitHub [does not allow authors to approve their own
  PRs](https://docs.github.com/en/pull-requests/how-tos/review-pull-requests/approving-a-pull-request-with-required-reviews).
  For the single-maintainer pilot, copy the entire command from Lazyfill's
  comment into a **new PR conversation comment** after reading the report.

  ```text
  /lazyfill approve <full 40-character head SHA>
  ```

  Only the configured account, matched by numeric ID and login, may confirm
  its own PR this way while it retains Maintain or Admin access. Earlier
  comments, edited comments, abbreviations and commands from other users
  do not count. Delete the confirmation to withdraw it. The check updates
  asynchronously. Wait for its new state before merging.

New commits require fresh review and human confirmation. The command never
submits a GitHub approval, bypasses CI, or merges. A regular approval by
another eligible maintainer is also valid on the pilot maintainer's PRs.

## Operation

1. The event listener checks the official workflow, PR identity and CI on
   GitHub. For ordinary PRs an isolated read-only reviewer returns structured
   findings. Only complete reviews or an early blocking finding in one of
   the first four rubrics can be published.
2. The listener signs a `lazyfill-review-v2` repository dispatch. The
   payload binds the PR number, head, base and SHA-256 digest of the title
   and body. The HMAC covers the repository, event and entire payload.
   Public review text must exclude secrets, prompts and model logs.
3. The [workflow](../../.github/workflows/lazyfill.yml) runs trusted code
   from the default branch. It checks the signature, sender, PR, changed
   paths, human roles, reviews and checks. GitHub Actions must report
   successful `build` and `build_blueprint` jobs. Other failing or pending
   jobs also stop delivery. Only the Lazyfill App's own gate is excluded.
4. Lazyfill posts a report once per PR, commit and description digest. The
   review threads land first and the scoreboard last, so a visible scoreboard
   never names a finding without its thread. A retry adopts the threads an
   interrupted run left behind. Later
   review and comment events reconcile the current human decision using
   that App's check and report. Reconnecting the listener catches missed
   events. The existing decision stays tied to the head when unrelated
   changes land on main. A change to the PR description triggers fresh review.

Restrict the `lazyfill-publisher` environment to `main`. Store
`LAZYFILL_CLIENT_ID` as a variable and `LAZYFILL_PRIVATE_KEY` and
`LAZYFILL_REPORT_KEY` as secrets. The listener alone shares the report key
(32 random bytes encoded as lowercase hex). Only Actions receives the App
private key. The App installation covers EconCSLib alone. The short-lived
token requests Pull requests and Checks write access, plus implicit Metadata
read access. PR conversation comments use the issues endpoint, which rejected
an Issues-only comment permission in the pilot. The publisher allows writes
only to PR comments, new file-level review threads on the reviewed commit,
the configured review request and check runs. Both
jobs use read-only built-in tokens. PR tests receive no deployment credentials.

After the publisher lands on main, require `Lazyfill / review` from the
Lazyfill App (ID `6182252`) alongside the existing CI rules. Keep GitHub's
native minimum approval count at zero during the self-confirmation pilot.
The App check enforces the human requirement. A missing required check
blocks merging. GitHub attaches checks to commits, so avoid sharing a head
commit between open PRs. Event delivery and GitHub writes are asynchronous.

To pause publishing, disable the workflow and cancel active runs. Monitor
the listener and reviewer, and inspect the Actions log and check on the
exact head if delivery stalls. A dispatch receipt alone does not establish
success. Run the [offline tests](../../tests/test_lazyfill.py) from the root.

```sh
python3 -m unittest discover -s tests -p 'test_lazyfill.py'
```
