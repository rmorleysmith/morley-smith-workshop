#!/bin/bash
# External absence searches (gh code search, stdout only). Paced for the 10/min code-search limit.
until [ "$(gh api rate_limit --jq .resources.code_search.remaining)" -ge 6 ]; do sleep 5; done
for args in "gross_zagier --repo anthropics/fermats-last-theorem" "gross_zagier --repo google-deepmind/formal-conjectures" "GrossZagier --repo google-deepmind/formal-papers" "Kato --repo google-deepmind/formal-papers" "canonicalHeight --repo anthropics/fermats-last-theorem" "Kolyvagin --repo google-deepmind/formal-papers"; do
  echo "== gh search code $args"; gh search code $args --limit 6 2>&1 | cut -c1-220 | head -6; sleep 7
done
