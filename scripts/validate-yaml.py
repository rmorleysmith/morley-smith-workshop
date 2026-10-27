"""Check every Workshop/*/formalization.yaml against the formalization.yaml v0.4 schema.

The schema is vendored from github.com/mathlib-initiative/formalization.yaml (schema/v0.4.schema.json).
Needs PyYAML and jsonschema.
"""
import json
import pathlib
import sys

import jsonschema
import yaml

root = pathlib.Path(__file__).resolve().parent.parent
schema = json.loads((root / "scripts/schema/formalization-v0.4.schema.json").read_text())
validator = jsonschema.Draft7Validator(schema)
status = 0
for f in sorted(root.glob("Workshop/*/formalization.yaml")):
    errors = list(validator.iter_errors(yaml.safe_load(f.read_text())))
    print(("PASS  " if not errors else "FAIL  ") + f.parent.name + "  formalization.yaml")
    for e in errors:
        print(f"      {list(e.path)}: {e.message}")
    status |= bool(errors)
sys.exit(status)
