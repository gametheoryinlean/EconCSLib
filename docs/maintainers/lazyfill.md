# Lazyfill advisory comments

Lazyfill publishes AI review notes on open, non-draft pull requests targeting
`gametheoryinlean/EconCSLib`'s `main`. A human with the current GitHub
**Maintain** or **Admin** role must approve the exact head commit first. The
author cannot supply this approval. A new head requires a fresh approval.
Dismissing the review or requesting changes supersedes that reviewer's approval.
An ordinary comment leaves the decision unchanged.

The [workflow](../../.github/workflows/lazyfill.yml) writes one conversation
comment per PR and head as [`lazyfill[bot]`](https://github.com/apps/lazyfill). The heading identifies
Lazyfill and the text identifies both commits. Old comments remain historical.
The bot never submits a GitHub review, pushes commits or merges. Branch
protection and human decisions remain independent of the advisory.

## Delivery

1. An external listener receives PR, review and CI notifications. It checks
   approvals against GitHub before asking an isolated reviewer for a report.
   The reviewer reads the PR and returns structured results. Its credentials
   and prompts stay outside Actions.
2. The listener checks the live PR again and sends a
   [repository dispatch](https://docs.github.com/en/rest/repos/repos#create-a-repository-dispatch-event)
   of type `lazyfill-advisory-v1`. The publisher trusts a current human
   maintainer as the report sender. The sender attests to the source of the
   model results. That identity alone cannot replace the required PR review.
3. A job on the default branch loads the [publisher](../../scripts/lazyfill.py)
   from the workflow commit. It reads the event as JSON and checks the sender,
   PR, reviewer roles, current checks, description and commit pair against GitHub.
   Only successful GitHub Actions checks named `build` and `build_blueprint`
   satisfy the required checks. Pending or failed checks also prevent publication.
   The job serializes deliveries per PR and checks for an existing marker from
   Lazyfill's numeric bot identity. Only the final comment request writes to the PR.

Both jobs use a read-only built-in workflow token. Only the publication job
can use the `lazyfill-publisher` environment. It checks out the default branch
commit and requests a short-lived installation token from the organization's
private Lazyfill GitHub App. The app has Issues write and Metadata read on
EconCSLib alone. The publisher checks the app slug, uses its token only to
create the conversation comment and checks the returned author. Missing app
credentials stop publication.
The final GitHub read and comment creation are separate requests, so a change
during that interval can leave a comment on a superseded commit.

## Report contract

The dispatch's `client_payload` contains a positive integer `number`, lowercase
40-digit `head` and `base` commit hashes, the `intent` digest computed by
`scripts.lazyfill.intent` from the title and body, and `results` keyed by rubric.
Send only review text intended for public display. Keep tokens, raw prompts,
model logs and unrelated source material out of the event.

Each rubric has a verdict, summary and findings. An `approve` result has no
findings. Each other result includes a location, issue, evidence and suggested
fix. A blocking finding in scope, correctness, architecture or reuse can
terminate the review early. The publisher labels the remaining rubrics as
skipped. Other partial reviews cannot be published. The
[offline tests](../../tests/test_lazyfill.py) include example payloads.

## Operation

Merging the workflow into the official default branch makes it available to
the external listener. A running listener and reviewer are necessary for
automatic delivery. The pilot listener uses a development webhook connection
and takes a fresh snapshot after reconnecting.

Restrict the `lazyfill-publisher` Actions environment to the `main` branch.
Keep `LAZYFILL_CLIENT_ID` in its variables and `LAZYFILL_PRIVATE_KEY` in its
secrets. To rotate the key, generate a new key pair in the app settings,
update the environment secret, verify delivery and then retire the old key.
Never give the private key to the listener or the reviewer.

To stop publication, disable **Lazyfill** in Actions and cancel active runs.
Check the publication step's status before retrying a delivery. An existing
bot comment for that head prevents duplicate posting.

Run the publisher tests from the repository root.

```sh
python3 -m unittest discover -s tests -p 'test_lazyfill.py'
```
