"""Integer planning for Lifetime.lifetime_wire. No inference from packet logs."""
import argparse
import json


def estimate(sessions, checks, starts, target=96, documents=False, stream=False):
    """Use the entire start allowance for missing slots, even with zero peer checks."""
    for name, value in (("sessions", sessions), ("checks", checks), ("starts", starts)):
        if type(value) is not int or not 0 <= value < 2**63:
            raise ValueError(name + " must be an integer in 0..2^63-1")
    if type(target) is not int or not 1 <= target <= 8704:
        raise ValueError("target must be an integer in 1..8704")
    if type(documents) is not bool:
        raise ValueError("documents must be a boolean")
    if type(stream) is not bool or (stream and documents):
        raise ValueError("choose a single accounting mode")
    high = 2 * checks + starts + int(documents or stream)
    guesses = 8 if documents or stream else 0
    per_session = (high << (8704 - 128)) + (guesses << (8704 - 512)) + checks
    total = sessions * per_session
    ceiling = 1 << (8704 - target)
    return {
        "model": ("Stream.lifetime_stream" if stream else
                  "Transition.lifetime_documents" if documents else "Lifetime.lifetime_wire"),
        "scope": ("all stream sessions including terminal, trusted local requests, no grants"
                  if stream else "control-only sessions, one designated carrier, no grants or terminal use"
                  if documents else "round model only, synchronized private handoff, no control frames"),
        "sessions": sessions, "checks_per_session": checks,
        "missing_slots_per_session": starts,
        "numerator_over_2_pow_128": sessions * high,
        "additional_numerator_over_2_pow_512": sessions * guesses,
        "additional_numerator_over_2_pow_8704": sessions * checks,
        "target_bits": target, "meets_target": total <= ceiling,
        "guaranteed_bits": max(0, 8704 - (total - 1).bit_length()) if total else None,
        "max_sessions_at_target": ceiling // per_session if per_session else None,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for field in ("sessions", "checks", "starts"):
        parser.add_argument("--" + field, type=int, required=True)
    parser.add_argument("--target", type=int, default=96)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--stream", action="store_true", help="all stream epochs including terminal")
    mode.add_argument("--documents", action="store_true",
                        help="count control sessions only, excluding the terminal application session")
    args = parser.parse_args()
    try:
        report = estimate(**vars(args))
    except ValueError as error:
        parser.error(str(error))
    print(json.dumps(report, indent=2))
    return 0 if report["meets_target"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
