"""Print exact, independently replayable counterexample certificates."""
import json
from dyadic import trajectory

examples = []
for name, k, b in [
    ("length_at_most_exponent", 29, 390601287),
    ("length_at_most_log_numerator", 16, 29),
]:
    steps = list(trajectory(k, b))
    examples.append(dict(rejected_claim=name, k=k, numerator=b,
                         length=len(steps),
                         remainders=[s[0] for s in steps]+[0],
                         digits=[s[1] for s in steps]))
print(json.dumps(examples, indent=2))
